import Seely.Syntax

namespace Seely

/--
  Contexto: Lista de declaraciones (Γ).
-/
inductive Context where
  | empty : Context
  | extend : Context → Name → Ty → Context
deriving Repr

/--
  Busca el tipo de una variable en el contexto.
  Devuelve `some Ty` si encuentra la variable, o `none` si no existe.
-/
def lookup (Γ : Context) (x : Name) : Option Ty :=
  match Γ with
  | Context.empty => none
  | Context.extend ctx n t =>
      if x == n then some t
      else lookup ctx x

mutual
  /--
    Substitución en Tipos: T[s/x]
  -/
  def subst_ty (s : Tm) (x : Name) (T : Ty) : Ty :=
    match T with
    | Ty.unit => Ty.unit

    | Ty.eq a b =>
        Ty.eq (subst_tm s x a) (subst_tm s x b)

    | Ty.pi y dom cod =>
        let dom' := subst_ty s x dom
        -- Si 'y' oculta a 'x', no entramos en el codominio
        if y == x then Ty.pi y dom' cod
        else Ty.pi y dom' (subst_ty s x cod)

    | Ty.sigma y dom cod =>
        let dom' := subst_ty s x dom
        if y == x then Ty.sigma y dom' cod
        else Ty.sigma y dom' (subst_ty s x cod)

    | Ty.fnc n args =>
        Ty.fnc n (args.map (subst_tm s x))

  /--
    Substitución en Términos: t[s/x]
  -/
  def subst_tm (s : Tm) (x : Name) (t : Tm) : Tm :=
    match t with
    | Tm.var v =>
        if v == x then s else t

    | Tm.star => Tm.star

    | Tm.app f a =>
        Tm.app (subst_tm s x f) (subst_tm s x a)

    | Tm.lam v ty body =>
        let ty' := subst_ty s x ty
        if v == x then Tm.lam v ty' body
        else Tm.lam v ty' (subst_tm s x body)

    | Tm.pair a b =>
        Tm.pair (subst_tm s x a) (subst_tm s x b)

    | Tm.fst p => Tm.fst (subst_tm s x p)
    | Tm.snd p => Tm.snd (subst_tm s x p)

    | Tm.refl a => Tm.refl (subst_tm s x a)

    | Tm.J y B base a b eq =>
        -- 'y' liga solamente dentro de B
        let B' :=
          if y == x then B
          else subst_ty s x B

        Tm.J y B'
             (subst_tm s x base)
             (subst_tm s x a)
             (subst_tm s x b)
             (subst_tm s x eq)

    | Tm.fnc n args =>
        Tm.fnc n (args.map (subst_tm s x))
end


/--
  Relación de tipado: (HasType) Γ ⊢ t : T
  Corresponde a las reglas de formación de Seely.
-/
inductive HasType : Context → Tm → Ty → Prop where
  -- (var) Regla estricta: La variable debe existir en Γ
  | var {Γ : Context} {x : Name} {T : Ty} :
    lookup Γ x = some T →
    HasType Γ (Tm.var x) T

  -- (1 I) Unidad
  | star {Γ : Context} :
    HasType Γ Tm.star Ty.unit

  -- (Π I) Función dependiente
  | lam {Γ : Context} {x : Name} {A B : Ty} {t : Tm} :
    HasType (Context.extend Γ x A) t B →
    HasType Γ (Tm.lam x A t) (Ty.pi x A B)

  -- (Π E) Aplicación de función dependiente
  | app {Γ : Context} {x : Name} {f a: Tm} {A B : Ty} :
    HasType Γ f (Ty.pi x A B) →
    HasType Γ a A →
    HasType Γ (Tm.app f a) (subst_ty a x B)

  -- (Σ I) Par dependiente
  | pair {Γ : Context} {x : Name} {a b : Tm} {A B : Ty} :
    HasType Γ a A →
    HasType Γ b (subst_ty a x B) →
    HasType Γ (Tm.pair a b) (Ty.sigma x A B)

  -- (Σ E1) Primera proyección
  | fst {Γ : Context} {p : Tm} {x : Name} {A B : Ty} :
    HasType Γ p (Ty.sigma x A B) →
    HasType Γ (Tm.fst p) A

  -- (Σ E2) Segunda proyección
  | snd {Γ : Context} {p : Tm} {x : Name} {A B : Ty} :
    HasType Γ p (Ty.sigma x A B) →
    HasType Γ (Tm.snd p) (subst_ty (Tm.fst p) x B)

  -- (eq I) Reflexividad
  | refl {Γ : Context} {a : Tm} {A : Ty} :
    HasType Γ a A →
    HasType Γ (Tm.refl a) (Ty.eq a a)

  -- (eq E) Eliminación de igualdad (J)
  -- Requiere que 'a' y 'b' sean términos válidos de algún tipo 'A'.
  | J {Γ : Context} {y : Name} {B A : Ty} {base a b eq : Tm} :
    HasType Γ a A →  -- 'a' es válido
    HasType Γ b A →  -- 'b' es válido
    HasType Γ eq (Ty.eq a b) → -- prueba de a=b
    HasType Γ base (subst_ty a y B) → -- caso base
    HasType Γ (Tm.J y B base a b eq) (subst_ty b y B)

end Seely
