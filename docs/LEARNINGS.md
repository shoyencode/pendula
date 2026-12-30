# Known traps

One line per trap: what misleads, and what to do instead. A trap that comes back becomes an automatic check.

- The official checker's step limit (`maxKernelSteps`) adds up over a whole process: after enough checks it refuses even `f(x) = x` with `KERNEL_STEPS`. A program that compares checkers must run each official check in its own dedicated thread.
