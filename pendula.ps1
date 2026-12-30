$ErrorActionPreference = 'Stop'
$oldPath = $env:Path
$oldLeanPath = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    $bin = if ($env:PENDULA_LEAN_HOME) { Join-Path $env:PENDULA_LEAN_HOME 'bin' }
           else { Get-Command lean.exe -CommandType Application -ErrorAction SilentlyContinue |
                   Select-Object -First 1 -ExpandProperty Path | Split-Path -Parent }
    if (!$bin -or !(Test-Path -LiteralPath "$bin\..\lib\lean\Init.olean") -or
        !(Test-Path -LiteralPath "$bin\lake.exe") -or !(Test-Path -LiteralPath "$bin\lean.exe")) {
        [Console]::Error.WriteLine('P1204: PENDULA_LEAN_HOME doit designer la distribution Windows de Lean 4.37.1.')
        exit 2
    }
    $bin = (Resolve-Path -LiteralPath $bin).Path
    $env:Path = "$bin;$oldPath"
    $env:LEAN_PATH = $null
    $version = & "$bin\lean.exe" --version
    if ($LASTEXITCODE -ne 0 -or $version -cne 'Lean (version 4.37.1, x86_64-w64-windows-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)') {
        [Console]::Error.WriteLine("TOOLCHAIN_MISMATCH: $version")
        exit 2
    }
    $reader = !(Test-Path -LiteralPath .\Main.lean -PathType Leaf)
    if ($args[0] -ceq 'setup' -and $args.Count -eq 1) {
        $target = if ($reader) { '+Pendula.Command' } else { 'Pendula' }
        & "$bin\lake.exe" --no-cache --rehash -q build $target
        if ($LASTEXITCODE -ne 0) {exit 2}
        $args = @('doctor')
    }
    $entry = 'Main.lean'
    if ($args[0] -cin 'doctor','verify') {
        $entry = if ($args[0] -ceq 'doctor') { 'tools\Doctor.lean' } else { 'Verify.lean' }
        $args = @($args | Select-Object -Skip 1)
    } elseif ($reader) {
        [Console]::Error.WriteLine('READER_ONLY: doctor | verify')
        exit 2
    }
    & "$bin\lake.exe" --no-cache env "$bin\lean.exe" -DwarningAsError=true --run $entry @args
    exit $LASTEXITCODE
} finally {
    $env:Path = $oldPath
    $env:LEAN_PATH = $oldLeanPath
    Pop-Location
}
