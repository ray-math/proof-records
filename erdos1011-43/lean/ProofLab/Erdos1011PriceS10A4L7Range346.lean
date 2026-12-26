import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range346Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range346Table : List Erdos1011PriceWitness := [
  ⟨346, 2, 8, 6, 40⟩,
  ⟨346, 8, 8, 8, 40⟩,
  ⟨346, 10, 8, 8, 64⟩,
  ⟨346, 16, 8, 8, 40⟩,
  ⟨346, 18, 8, 8, 64⟩,
  ⟨346, 64, 8, 6, 40⟩,
  ⟨346, 66, 8, 8, 64⟩,
  ⟨346, 72, 8, 8, 64⟩,
  ⟨346, 74, 8, 8, 72⟩,
  ⟨346, 80, 8, 8, 64⟩,
  ⟨346, 82, 8, 8, 72⟩,
  ⟨346, 256, 8, 8, 40⟩,
  ⟨346, 258, 8, 8, 64⟩,
  ⟨346, 264, 6, 8, 64⟩,
  ⟨346, 266, 6, 8, 70⟩,
  ⟨346, 272, 6, 8, 64⟩,
  ⟨346, 274, 6, 8, 70⟩,
  ⟨346, 320, 8, 8, 64⟩,
  ⟨346, 322, 8, 8, 72⟩,
  ⟨346, 328, 6, 8, 70⟩,
  ⟨346, 330, 6, 8, 64⟩,
  ⟨346, 336, 6, 8, 70⟩,
  ⟨346, 338, 6, 8, 64⟩,
  ⟨347, 1, 8, 8, 48⟩,
  ⟨347, 2, 8, 6, 48⟩,
  ⟨347, 8, 8, 6, 48⟩,
  ⟨347, 9, 6, 8, 78⟩,
  ⟨347, 10, 8, 8, 80⟩,
  ⟨347, 16, 8, 6, 48⟩,
  ⟨347, 17, 6, 8, 78⟩,
  ⟨347, 18, 8, 8, 80⟩,
  ⟨347, 64, 8, 6, 48⟩,
  ⟨347, 66, 8, 8, 80⟩,
  ⟨347, 72, 8, 8, 80⟩,
  ⟨347, 74, 6, 8, 96⟩,
  ⟨347, 80, 8, 8, 80⟩,
  ⟨347, 82, 6, 8, 96⟩,
  ⟨347, 256, 8, 8, 48⟩,
  ⟨347, 257, 6, 8, 72⟩,
  ⟨347, 258, 6, 8, 78⟩,
  ⟨347, 264, 6, 8, 78⟩,
  ⟨347, 265, 6, 8, 84⟩,
  ⟨347, 266, 6, 8, 90⟩,
  ⟨347, 272, 6, 8, 78⟩,
  ⟨347, 273, 6, 8, 84⟩,
  ⟨347, 274, 6, 8, 90⟩,
  ⟨347, 320, 6, 8, 78⟩,
  ⟨347, 322, 6, 8, 90⟩,
  ⟨347, 328, 6, 8, 90⟩,
  ⟨347, 330, 6, 8, 90⟩,
  ⟨347, 336, 6, 8, 90⟩,
  ⟨347, 338, 6, 8, 90⟩,
  ⟨348, 4, 8, 8, 40⟩,
  ⟨348, 8, 8, 8, 40⟩,
  ⟨348, 16, 8, 8, 40⟩,
  ⟨348, 20, 8, 8, 64⟩,
  ⟨348, 64, 8, 6, 40⟩,
  ⟨348, 68, 8, 8, 64⟩,
  ⟨348, 72, 8, 8, 64⟩,
  ⟨348, 80, 8, 8, 64⟩,
  ⟨348, 84, 8, 8, 72⟩,
  ⟨348, 256, 8, 8, 40⟩,
  ⟨348, 260, 8, 8, 64⟩,
  ⟨348, 264, 8, 8, 64⟩,
  ⟨348, 272, 8, 8, 64⟩,
  ⟨348, 276, 8, 8, 72⟩,
  ⟨348, 320, 8, 8, 64⟩,
  ⟨348, 324, 8, 8, 72⟩,
  ⟨348, 328, 6, 8, 72⟩,
  ⟨348, 336, 8, 8, 72⟩,
  ⟨348, 340, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range346Keys : erdos1011PriceS10A4L7Range346Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range346Domain 346 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range346Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range346Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range346 {R J : Nat}
    (hR : 346 ≤ R ∧ R < 349) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range346Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range346Keys erdos1011PriceS10A4L7Range346Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range346
