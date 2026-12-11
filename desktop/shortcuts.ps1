# Called by install.py with the executable just compiled from this checkout.
[CmdletBinding()]
param(
    [Parameter(Mandatory, Position=0)][string]$Source,
    [switch]$StartAtLogin,
    [switch]$Hidden
)
$ErrorActionPreference = 'Stop'

if (Get-Process -Name sprinkler-desktop -ErrorAction SilentlyContinue) {
    throw 'Quit the existing Sprinkler controller from its tray menu before installing.'
}
$dir = Join-Path $env:LOCALAPPDATA 'SprinklerController'
$exe = Join-Path $dir 'sprinkler-desktop.exe'
New-Item -ItemType Directory -Force -Path $dir | Out-Null
Copy-Item -LiteralPath $source -Destination $exe -Force
$shell = New-Object -ComObject WScript.Shell
function Set-SprinklerShortcut([string]$Folder, [string]$Arguments) {
    $link = Join-Path ([Environment]::GetFolderPath($Folder)) 'Sprinkler Controller.lnk'
    $shortcut = $shell.CreateShortcut($link)
    $shortcut.TargetPath = $exe
    $shortcut.WorkingDirectory = $dir
    $shortcut.Arguments = $Arguments
    $shortcut.Save()
}
Set-SprinklerShortcut 'Programs' ''
if ($StartAtLogin) { Set-SprinklerShortcut 'Startup' '--hidden' }
$options = @{ FilePath = $exe; WorkingDirectory = $dir; PassThru = $true }
if ($Hidden) { $options.ArgumentList = '--hidden' }
$app = Start-Process @options
Start-Sleep -Seconds 3
if ($app.HasExited) { throw 'Controller exited during startup. Check Windows graphics support.' }
Write-Host 'Controller installed. Close the window to keep the tray icon available.'
