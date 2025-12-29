namespace Seely

-- Abreviación para variables
abbrev Name := String

mutual
/--
  Definción de tipos siguiendo a Seely 1.1.1
-/
inductive Ty where
  -- (ii) Tipo unitario
  | unit : Ty

  -- (iii) Tipo igualdad
  | eq  : Tm → Tm → Ty

  -- (iv) Tipo función dependiente
  | pi : Name → Ty → Ty → Ty

  -- (iv) Tipo par dependiente
  | sigma : Name → Ty → Ty → Ty

  -- (i) Constante de función de tipos
  | fnc : Name → List Tm → Ty

  deriving Repr

inductive Tm where
  -- (vbl) Variable
  | var : Name → Tm

  -- (1 I) Introducción del tipo unitario
  | star : Tm

  -- (Π I) Intoducción del tipo función dependiente
  | lam : Name → Ty → Tm → Tm

  -- (Π E) Eliminación del tipo función dependiente
  | app : Tm → Tm → Tm

  -- (Σ I) Introducción del tipo par dependiente
  | pair : Tm → Tm → Tm

  -- (Σ E1) Primera proyección del tipo par dependiente
  | fst : Tm → Tm

  -- (Σ E2) Segunda proyección del tipo par dependiente
  | snd : Tm → Tm

  -- (eq I) Introducción del tipo igualdad
  | refl : Tm → Tm

  -- (eq E) Eliminación del tipo igualdad
  | J : Name → Ty → Tm → Tm → Tm → Tm → Tm

  -- (fcn) Constante de función de términos
  | fnc : Name → List Tm → Tm
  deriving Repr
end

-- Caso función ordinaria
def Ty.arrow (A B : Ty) : Ty := Ty.pi "_" A B

end Seely
