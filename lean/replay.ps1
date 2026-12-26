[CmdletBinding()]
param(
    [switch]$Quick,
    [switch]$Fresh,
    [switch]$FetchCache,
    [ValidateRange(1, 64)] [int]$Threads = 3
)

$ErrorActionPreference = 'Stop'
$oldThreads = $env:LEAN_NUM_THREADS
$oldCache = $env:MATHLIB_CACHE_DIR
$oldPath = $env:Path
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = [string]$Threads
    if (-not $env:MATHLIB_CACHE_DIR) { $env:MATHLIB_CACHE_DIR = Join-Path $PSScriptRoot '.cache' }
    if (-not (Get-Command lake -ErrorAction SilentlyContinue)) {
        $env:Path = (Join-Path $HOME '.elan\bin') + [IO.Path]::PathSeparator + $env:Path
    }
    if ($FetchCache) {
        $imports = Get-ChildItem -Path 'StackBound/*.lean','C30aV2/*.lean','Av1324C30aLB/*.lean' |
            Select-String -Pattern '^(?:public )?import (Mathlib\.[\w.]+)' |
            ForEach-Object { $_.Matches[0].Groups[1].Value } | Sort-Object -Unique
        lake exe cache get $imports
        if ($LASTEXITCODE -ne 0) { throw "Mathlib cache fetch failed ($LASTEXITCODE)" }
    }
    $target = if ($Quick) { 'StackBound.Compact' } else { 'Solution' }
    $audit = if ($Quick) { 'QuickAudit.lean' } else { 'Audit.lean' }
    lake build $target
    if ($LASTEXITCODE -ne 0) { throw "Build failed ($LASTEXITCODE)" }
    lake env lean $audit
    if ($LASTEXITCODE -ne 0) { throw "Axiom audit failed ($LASTEXITCODE)" }
    if (-not $Quick) {
        lake env lean Sanity.lean
        if ($LASTEXITCODE -ne 0) { throw "Negative controls failed ($LASTEXITCODE)" }
    }
    if ($Fresh) {
        lake env leanchecker --fresh -v $target
        if ($LASTEXITCODE -ne 0) { throw "Lean kernel replay failed ($LASTEXITCODE)" }
    }
}
finally {
    Pop-Location
    $env:LEAN_NUM_THREADS = $oldThreads
    $env:MATHLIB_CACHE_DIR = $oldCache
    $env:Path = $oldPath
}
