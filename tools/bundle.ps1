param(
    [Parameter(Mandatory)][ValidateSet('pack','install')][string]$Action,
    [Parameter(Mandatory)][string]$Archive,
    [string]$Digest,
    [string]$Destination,
    [ValidateSet('full','reader')][string]$Role = 'full'
)
$ErrorActionPreference = 'Stop'
Add-Type -AssemblyName System.IO.Compression
Add-Type -AssemblyName System.IO.Compression.FileSystem
$root = Split-Path -Parent $PSScriptRoot
$path = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Archive)
$files = [ordered]@{}
foreach ($line in Get-Content -LiteralPath "$PSScriptRoot\files.txt" -Encoding ASCII) {
    if ($line -cnotmatch '^([RF]) ([A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)*)$' -or
        $Matches[2] -split '/' -match '^\.\.?$') { throw "MANIFEST: $line" }
    $files.Add($Matches[2], $Matches[1])
}
$files.Add('pendula.ps1', 'R')
$files.Add('tools/bundle.ps1', 'F')

if ($Action -eq 'pack') {
    $stream = [IO.File]::Open($path, 'CreateNew', 'Write', 'None')
    try {
        $zip = [IO.Compression.ZipArchive]::new($stream, 'Create')
        try {
            foreach ($name in $files.Keys) {
                $src = $root
                foreach ($part in $name.Split('/')) {
                    $src = Join-Path $src $part
                    if ((Get-Item -Force -LiteralPath $src).Attributes -band [IO.FileAttributes]::ReparsePoint) {
                        throw "LINK: $name"
                    }
                }
                $entry = $zip.CreateEntry($name, [IO.Compression.CompressionLevel]::Optimal)
                $entry.LastWriteTime = [DateTimeOffset]::new(2000,1,1,0,0,0,[TimeSpan]::Zero)
                $writer = $entry.Open()
                try {
                    $inputFile = [IO.File]::OpenRead($src)
                    try { $inputFile.CopyTo($writer) } finally { $inputFile.Dispose() }
                } finally { $writer.Dispose() }
            }
        } finally { $zip.Dispose() }
    } catch {
        $stream.Dispose()
        [IO.File]::Delete($path)
        throw
    } finally { $stream.Dispose() }
    (Get-FileHash -LiteralPath $path -Algorithm SHA256).Hash.ToLowerInvariant()
    exit 0
}

if ($Digest -notmatch '^[0-9a-f]{64}$' -or !$Destination) {
    throw 'USAGE: install ARCHIVE SHA256 NEW_DIRECTORY [full|reader]'
}
$dest = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Destination)
$stream = [IO.File]::Open($path, 'Open', 'Read', 'Read')
try {
    if ((Get-FileHash -InputStream $stream -Algorithm SHA256).Hash -ne $Digest) { throw 'ARCHIVE_SHA256' }
    $stream.Position = 0
    $zip = [IO.Compression.ZipArchive]::new($stream, 'Read')
    try {
        # Compare the entire ordered inventory before creating the destination.
        if ($zip.Entries.Count -ne $files.Count) { throw 'ARCHIVE_INVENTORY' }
        $i = 0
        foreach ($name in $files.Keys) {
            $entry = $zip.Entries[$i++]
            if (!$entry.FullName.Equals($name) -or $entry.Length -gt 2MB) { throw "ARCHIVE_ENTRY: $name" }
        }
        New-Item -ItemType Directory -Path $dest -ErrorAction Stop | Out-Null
        foreach ($entry in $zip.Entries) {
            if ($Role -eq 'reader' -and $files[$entry.FullName] -ne 'R') { continue }
            $file = Join-Path $dest $entry.FullName
            [IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($file)) | Out-Null
            [IO.Compression.ZipFileExtensions]::ExtractToFile($entry, $file, $false)
        }
    } finally { $zip.Dispose() }
} finally { $stream.Dispose() }
[IO.File]::WriteAllText((Join-Path $dest 'package.sha256'), $Digest.ToLowerInvariant(), [Text.Encoding]::ASCII)
& "$dest\pendula.ps1" setup
exit $LASTEXITCODE
