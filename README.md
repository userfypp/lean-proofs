# Demostraciones en Lean

[![Lean](https://github.com/userfypp/demostraciones-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/userfypp/demostraciones-lean/actions/workflows/lean.yml)

Demostraciones matemáticas verificadas por **Lean 4**, como introducción a la
demostración asistida por IA. Si `lake build` termina sin errores, cada teorema
está comprobado por el núcleo de Lean.

📖 **[Guía: qué es, cómo funciona y valoración](docs/guia.md)**

## Contenido

| Teorema | Fichero | Técnica |
|---|---|---|
| Fórmula de Gauss · suma de impares = n² | [Basico/Sumas](Demostraciones/Basico/Sumas.lean) | Inducción |
| **Infinitos primos** (Euclides, desde cero) | [Basico/Euclides](Demostraciones/Basico/Euclides.lean) | Inducción fuerte |
| **√2 es irracional** | [Basico/RaizDeDos](Demostraciones/Basico/RaizDeDos.lean) | Descenso infinito |
| Collatz: verificado hasta 1000, caso general abierto | [Conjeturas/Collatz](Demostraciones/Conjeturas/Collatz.lean) | Cálculo ≠ prueba |
| Euclides y √2 en Mathlib · puente `Primo ↔ Nat.Prime` | [ConMathlib/Primos](Demostraciones/ConMathlib/Primos.lean) | Reutilizar lemas |
| Gauss con `∑` · **Teorema de Nicómaco** | [ConMathlib/Sumas](Demostraciones/ConMathlib/Sumas.lean) | `Finset`, `ring` |
| Medias aritmética/geométrica · `x + 1/x ≥ 2` | [ConMathlib/Desigualdades](Demostraciones/ConMathlib/Desigualdades.lean) | `nlinarith`, `positivity` |
| Un enunciado **falso** que Lean rechaza | [Ejemplos/TeoremaFalso](Ejemplos/TeoremaFalso.lean) | Control negativo |

## Estructura

```text
.
├── Demostraciones.lean        # raíz: importa todo lo que se verifica
├── Demostraciones/
│   ├── Basico/                # solo el núcleo de Lean, sin dependencias
│   ├── Conjeturas/            # problemas abiertos
│   └── ConMathlib/            # usando la biblioteca Mathlib
├── Ejemplos/                  # ficheros que no se compilan con la biblioteca
├── docs/guia.md               # introducción y valoración
├── lakefile.toml              # proyecto y dependencias (Mathlib v4.36.0)
└── lean-toolchain             # versión de Lean (4.36.0)
```

## Uso

Instala [elan](https://github.com/leanprover/elan) (en macOS: `brew install elan-init`) y:

```bash
lake exe cache get   # descarga Mathlib precompilada (~5 GB, solo la primera vez)
lake build           # verifica todas las demostraciones
```

Para ver un fallo a propósito:

```bash
lake env lean Ejemplos/TeoremaFalso.lean
```

Para editar con información en vivo, abre la carpeta en VS Code con la extensión
**Lean 4**.

## Añadir una demostración

1. Crea `Demostraciones/<Tema>/<Nombre>.lean` (nombres en `UpperCamelCase`).
2. Empieza con `module`, los `public import` y `@[expose] public section`;
   escribe dentro de `namespace Demostraciones`.
3. Añade `public import Demostraciones.<Tema>.<Nombre>` en `Demostraciones.lean`.
4. `lake build`.
