import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range346Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range346Table : List Erdos1011PriceWitness := [
  ⟨346, 2, 8, 6, 44⟩,
  ⟨346, 8, 8, 8, 44⟩,
  ⟨346, 10, 8, 8, 70⟩,
  ⟨346, 16, 8, 8, 44⟩,
  ⟨346, 18, 8, 8, 68⟩,
  ⟨346, 64, 8, 6, 44⟩,
  ⟨346, 66, 8, 6, 68⟩,
  ⟨346, 72, 8, 8, 68⟩,
  ⟨346, 74, 6, 8, 78⟩,
  ⟨346, 80, 8, 8, 70⟩,
  ⟨346, 82, 6, 8, 78⟩,
  ⟨346, 256, 8, 6, 44⟩,
  ⟨346, 258, 8, 8, 68⟩,
  ⟨346, 264, 8, 8, 68⟩,
  ⟨346, 266, 6, 8, 80⟩,
  ⟨346, 272, 8, 8, 68⟩,
  ⟨346, 274, 6, 8, 76⟩,
  ⟨346, 320, 8, 8, 68⟩,
  ⟨346, 322, 8, 8, 76⟩,
  ⟨346, 328, 6, 8, 76⟩,
  ⟨346, 330, 8, 8, 74⟩,
  ⟨346, 336, 6, 8, 80⟩,
  ⟨346, 338, 8, 8, 74⟩,
  ⟨347, 1, 6, 8, 48⟩,
  ⟨347, 2, 8, 6, 50⟩,
  ⟨347, 8, 8, 6, 50⟩,
  ⟨347, 9, 6, 8, 74⟩,
  ⟨347, 10, 6, 8, 82⟩,
  ⟨347, 16, 8, 6, 50⟩,
  ⟨347, 17, 6, 8, 74⟩,
  ⟨347, 18, 6, 8, 80⟩,
  ⟨347, 64, 8, 4, 48⟩,
  ⟨347, 65, 6, 8, 74⟩,
  ⟨347, 66, 6, 6, 80⟩,
  ⟨347, 72, 6, 6, 80⟩,
  ⟨347, 73, 6, 8, 88⟩,
  ⟨347, 74, 6, 8, 96⟩,
  ⟨347, 80, 6, 6, 82⟩,
  ⟨347, 81, 6, 8, 90⟩,
  ⟨347, 82, 6, 8, 94⟩,
  ⟨347, 256, 8, 6, 50⟩,
  ⟨347, 258, 6, 8, 80⟩,
  ⟨347, 264, 6, 8, 80⟩,
  ⟨347, 266, 6, 8, 96⟩,
  ⟨347, 272, 6, 8, 80⟩,
  ⟨347, 274, 6, 8, 92⟩,
  ⟨347, 320, 6, 6, 82⟩,
  ⟨347, 322, 6, 8, 94⟩,
  ⟨347, 328, 6, 8, 94⟩,
  ⟨347, 330, 6, 8, 100⟩,
  ⟨347, 336, 6, 8, 96⟩,
  ⟨347, 338, 6, 8, 98⟩,
  ⟨348, 4, 8, 8, 46⟩,
  ⟨348, 8, 8, 10, 44⟩,
  ⟨348, 16, 8, 8, 46⟩,
  ⟨348, 20, 8, 8, 72⟩,
  ⟨348, 64, 8, 6, 44⟩,
  ⟨348, 68, 8, 8, 70⟩,
  ⟨348, 72, 8, 8, 70⟩,
  ⟨348, 80, 8, 8, 70⟩,
  ⟨348, 84, 8, 8, 82⟩,
  ⟨348, 256, 8, 6, 46⟩,
  ⟨348, 260, 8, 8, 70⟩,
  ⟨348, 264, 8, 10, 70⟩,
  ⟨348, 272, 8, 8, 70⟩,
  ⟨348, 276, 8, 8, 80⟩,
  ⟨348, 320, 8, 6, 70⟩,
  ⟨348, 324, 8, 8, 78⟩,
  ⟨348, 328, 8, 10, 80⟩,
  ⟨348, 336, 8, 8, 80⟩,
  ⟨348, 340, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L9Range346Keys : erdos1011PriceS10A5L9Range346Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range346Domain 346 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range346Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range346Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range346 {R J : Nat}
    (hR : 346 ≤ R ∧ R < 349) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range346Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range346Keys erdos1011PriceS10A5L9Range346Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range346
