#!/usr/bin/env bash
set -euo pipefail

if (( $# == 0 )); then
    echo 'Usage: scripts/eda.sh <tool> [args...]' >&2
    exit 2
fi

# Git Bash reports the native drive path with pwd -W. WSL uses /mnt/<drive>.
case "$(uname -s)" in
    MINGW*|MSYS*|CYGWIN*)
        windows_cwd=$(pwd -W)
        drive=${windows_cwd:0:1}
        wsl_cwd="/mnt/${drive,,}${windows_cwd:2}"
        printf -v command 'export PATH=$HOME/tools/oss-cad-suite/bin:$PATH; cd %q && exec' "$wsl_cwd"
        printf -v args ' %q' "$@"
        # Prevent Git Bash from translating WSL paths in the command string.
        MSYS2_ARG_CONV_EXCL='*' exec wsl -d Ubuntu -e bash -lc "$command$args"
        ;;
    Linux*)
        # Also support invoking the wrapper from inside WSL Ubuntu.
        if [[ -z ${WSL_DISTRO_NAME:-} || $WSL_DISTRO_NAME != Ubuntu ]]; then
            echo 'EDA tools must run inside WSL Ubuntu.' >&2
            exit 2
        fi
        export PATH="$HOME/tools/oss-cad-suite/bin:$PATH"
        exec "$@"
        ;;
    *)
        echo 'Run this wrapper from Git Bash on Windows or WSL Ubuntu.' >&2
        exit 2
        ;;
esac
