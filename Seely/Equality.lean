import Seely.Syntax
import Seely.Typing

namespace Seely

/--
  Igualdad definicional: 'IsEq Γ A t s'.
  Significca que en el contexto Γ, los términos t y s son iguales en el tipo A.
-/

inductive IsEq : Context → Ty → Tm → Tm → Prop where

  -- 1. Relación de equivalencia
  | refl {Γ : Context} {A : Ty} {t : Tm} :
      HasType Γ t A ->
      IsEq Γ A t t
  | symm {Γ : Context} {A : Ty} {t s : Tm} :
      IsEq Γ A t s ->
      IsEq Γ A s t
  | trans {Γ : Context} {A : Ty} {t s u : Tm} :
      IsEq Γ A t s ->
      IsEq Γ A s u ->
      IsEq Γ A t u

  -- 2. Congruencia de tipos
  -- Si a = b en A y f : A → B, entonces f a = f b en B
  | cong_app {Γ : Context} {A B : Ty} {f g a b : Tm} {x : Name} :
      HasType Γ f (Ty.pi x A B) ->
      HasType Γ g (Ty.pi x A B) ->
      IsEq Γ (Ty.pi x A B) f g ->
      HasType Γ a A ->
      HasType Γ b A ->
      IsEq Γ A a b ->
      IsEq Γ (subst_ty a x B) (Tm.app f a) (Tm.app g b)

  | cong_lam {Γ : Context} {A B : Ty} {t s : Tm} {x : Name} :
      IsEq (Context.extend Γ x A) B t s ->
      IsEq Γ (Ty.pi x A B) (Tm.lam x A t) (Tm.lam x A s)

  -- Congruencia para pares dependientes
  | cong_pair {Γ : Context} {A B : Ty} {a1 a2 b1 b2 : Tm} {x : Name} :
      HasType Γ a1 A ->
      HasType Γ a2 A ->
      IsEq Γ A a1 a2 ->
      HasType Γ b1 B ->
      HasType Γ b2 B ->
      IsEq Γ B b1 b2 ->
      IsEq Γ (Ty.sigma x A B) (Tm.pair a1 b1) (Tm.pair a2 b2)

  | cong_fst {Γ : Context} {A B : Ty} {p q : Tm} {x : Name} :
      HasType Γ p (Ty.sigma x A B) ->
      HasType Γ q (Ty.sigma x A B) ->
      IsEq Γ (Ty.sigma x A B) p q ->
      IsEq Γ A (Tm.fst p) (Tm.fst q)

  | cong_snd {Γ : Context} {A B : Ty} {p q : Tm} {x : Name} :
      HasType Γ p (Ty.sigma x A B) ->
      HasType Γ q (Ty.sigma x A B) ->
      IsEq Γ (Ty.sigma x A B) p q ->
      IsEq Γ (subst_ty (Tm.fst p) x B) (Tm.snd p) (Tm.snd q)

  -- Congruencia para igualdad
  | cong_refl {Γ : Context} {A : Ty} {a b : Tm} :
      HasType Γ a A ->
      HasType Γ b A ->
      IsEq Γ A a b ->
      IsEq Γ (Ty.eq a a) (Tm.refl a) (Tm.refl b)
  | cong_J {Γ : Context} {A : Ty} {B : Ty} {base1 base2 a1 a2 b1 b2 eq1 eq2 : Tm} {y : Name} :
      HasType Γ base1 (subst_ty a1 y B) ->
      HasType Γ base2 (subst_ty a2 y B) ->
      IsEq Γ (subst_ty a1 y B) base1 base2 ->
      HasType Γ a1 A ->
      HasType Γ a2 A ->
      IsEq Γ A a1 a2 ->
      HasType Γ b1 (Ty.eq a1 a2) ->
      HasType Γ b2 (Ty.eq a1 a2) ->
      IsEq Γ (Ty.eq a1 a2) b1 b2 ->
      IsEq Γ (subst_ty a1 y B) (Tm.J y B base1 a1 a2 b1) (Tm.J y B base2 a2 a1 b2)

  -- 3. Reglas de Computación (Beta Reducción)
  -- Estas reglas definen cómo se "ejecutan" los términos.

  -- (Π β) (λx.t) a = t[a/x]
  | beta_pi {Γ : Context} {x : Name} {A B : Ty} {t a : Tm} :
      HasType (Context.extend Γ x A) t B →
      HasType Γ a A →
      IsEq Γ (subst_ty a x B)
           (Tm.app (Tm.lam x A t) a) -- La aplicación
           (subst_tm a x t)          -- El resultado sustituido

  -- (Σ β1) fst(<a,b>) = a
  | beta_fst {Γ : Context} {x : Name} {A B : Ty} {a b : Tm} :
      HasType Γ a A →
      HasType Γ b (subst_ty a x B) →
      IsEq Γ A (Tm.fst (Tm.pair a b)) a

  -- (Σ β2) snd(<a,b>) = b
  | beta_snd {Γ : Context} {x : Name} {A B : Ty} {a b : Tm} :
      HasType Γ a A →
      HasType Γ b (subst_ty a x B) →
      IsEq Γ (subst_ty a x B) (Tm.snd (Tm.pair a b)) b

  -- (J β) Reducción de la igualdad
  -- J(y.B, d, a, a, refl(a)) = d
  -- Si eliminamos una prueba de igualdad que es 'refl', recuperamos el caso base.
  | beta_J {Γ : Context} {y : Name} {B A : Ty} {a d : Tm} :
      HasType Γ a A →
      HasType Γ d (subst_ty a y B) →
      IsEq Γ (subst_ty a y B)
           (Tm.J y B d a a (Tm.refl a)) -- J aplicado a refl
           d


  -- 4. Reglas de Extensionalidad (Eta Expansión)
  -- Estas reglas dicen que dos objetos son iguales si sus "componentes" son iguales.

  -- (Π η) f = λx. f x
  -- Una función es igual a una lambda que aplica la función.
  | eta_pi {Γ : Context} {x : Name} {A B : Ty} {f : Tm} :
      HasType Γ f (Ty.pi x A B) →
      IsEq Γ (Ty.pi x A B)
           f
           (Tm.lam x A (Tm.app f (Tm.var x)))

  -- (Σ η) p = <fst p, snd p>
  -- Un par es igual al par formado por sus proyecciones.
  | eta_sigma {Γ : Context} {x : Name} {A B : Ty} {p : Tm} :
      HasType Γ p (Ty.sigma x A B) →
      IsEq Γ (Ty.sigma x A B)
           p
           (Tm.pair (Tm.fst p) (Tm.snd p))


  -- 5. Unicidad del objeto terminal
  -- (1 η) Todo término de tipo Unit es igual a star.
  | uniq_unit {Γ : Context} {t : Tm} :
      HasType Γ t Ty.unit →
      IsEq Γ Ty.unit t Tm.star

end Seely
