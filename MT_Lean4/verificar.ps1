$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
lake update
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
lake exe cache get
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
lake build
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
lake env lean Audit.lean
exit $LASTEXITCODE
