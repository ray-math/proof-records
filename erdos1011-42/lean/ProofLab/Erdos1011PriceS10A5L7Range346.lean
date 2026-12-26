import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range346Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range346Table : List Erdos1011PriceWitness := [
  ⟨346, 2, 10, 6, 48⟩,
  ⟨346, 8, 10, 8, 50⟩,
  ⟨346, 10, 8, 8, 80⟩,
  ⟨346, 16, 10, 8, 50⟩,
  ⟨346, 18, 8, 8, 78⟩,
  ⟨346, 64, 10, 6, 48⟩,
  ⟨346, 66, 10, 8, 76⟩,
  ⟨346, 72, 8, 8, 78⟩,
  ⟨346, 74, 8, 8, 90⟩,
  ⟨346, 80, 8, 8, 80⟩,
  ⟨346, 82, 8, 8, 90⟩,
  ⟨346, 256, 8, 10, 46⟩,
  ⟨346, 258, 8, 10, 72⟩,
  ⟨346, 264, 8, 10, 70⟩,
  ⟨346, 266, 6, 10, 80⟩,
  ⟨346, 272, 8, 10, 70⟩,
  ⟨346, 274, 6, 10, 80⟩,
  ⟨346, 320, 8, 10, 72⟩,
  ⟨346, 322, 8, 10, 82⟩,
  ⟨346, 328, 6, 10, 80⟩,
  ⟨346, 330, 8, 10, 74⟩,
  ⟨346, 336, 6, 10, 80⟩,
  ⟨346, 338, 8, 10, 74⟩,
  ⟨347, 1, 8, 8, 52⟩,
  ⟨347, 2, 8, 6, 52⟩,
  ⟨347, 8, 8, 6, 52⟩,
  ⟨347, 9, 6, 8, 86⟩,
  ⟨347, 10, 8, 8, 86⟩,
  ⟨347, 16, 8, 6, 52⟩,
  ⟨347, 17, 6, 8, 86⟩,
  ⟨347, 18, 8, 8, 84⟩,
  ⟨347, 64, 8, 6, 52⟩,
  ⟨347, 66, 8, 8, 84⟩,
  ⟨347, 72, 8, 8, 84⟩,
  ⟨347, 74, 8, 8, 104⟩,
  ⟨347, 80, 8, 8, 86⟩,
  ⟨347, 82, 8, 8, 104⟩,
  ⟨347, 256, 8, 8, 52⟩,
  ⟨347, 257, 6, 10, 76⟩,
  ⟨347, 258, 6, 8, 86⟩,
  ⟨347, 264, 6, 8, 86⟩,
  ⟨347, 265, 6, 10, 90⟩,
  ⟨347, 266, 6, 10, 100⟩,
  ⟨347, 272, 6, 8, 86⟩,
  ⟨347, 273, 6, 10, 90⟩,
  ⟨347, 274, 6, 10, 100⟩,
  ⟨347, 320, 6, 8, 86⟩,
  ⟨347, 322, 6, 10, 100⟩,
  ⟨347, 328, 6, 10, 100⟩,
  ⟨347, 330, 6, 10, 102⟩,
  ⟨347, 336, 6, 10, 100⟩,
  ⟨347, 338, 6, 10, 102⟩,
  ⟨348, 4, 8, 8, 50⟩,
  ⟨348, 8, 8, 10, 48⟩,
  ⟨348, 16, 10, 8, 48⟩,
  ⟨348, 20, 8, 8, 76⟩,
  ⟨348, 64, 10, 6, 48⟩,
  ⟨348, 68, 8, 8, 74⟩,
  ⟨348, 72, 8, 10, 74⟩,
  ⟨348, 80, 8, 8, 76⟩,
  ⟨348, 84, 8, 10, 86⟩,
  ⟨348, 256, 8, 10, 48⟩,
  ⟨348, 260, 8, 10, 72⟩,
  ⟨348, 264, 8, 10, 70⟩,
  ⟨348, 272, 8, 10, 74⟩,
  ⟨348, 276, 8, 10, 82⟩,
  ⟨348, 320, 8, 10, 74⟩,
  ⟨348, 324, 8, 10, 82⟩,
  ⟨348, 328, 8, 10, 80⟩,
  ⟨348, 336, 8, 10, 84⟩,
  ⟨348, 340, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L7Range346Keys : erdos1011PriceS10A5L7Range346Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range346Domain 346 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range346Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range346Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range346 {R J : Nat}
    (hR : 346 ≤ R ∧ R < 349) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range346Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range346Keys erdos1011PriceS10A5L7Range346Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range346
