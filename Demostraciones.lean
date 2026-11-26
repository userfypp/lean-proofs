module

/-
Raíz de la biblioteca `Demostraciones`.
`lake build` verifica todo lo que se importa aquí.
-/

-- Sin dependencias: solo el núcleo de Lean
public import Demostraciones.Basico.Sumas
public import Demostraciones.Basico.Euclides
public import Demostraciones.Basico.RaizDeDos
public import Demostraciones.Conjeturas.Collatz

-- Con Mathlib
public import Demostraciones.ConMathlib.Primos
public import Demostraciones.ConMathlib.Sumas
public import Demostraciones.ConMathlib.Desigualdades
