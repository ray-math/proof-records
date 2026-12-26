import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range218Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range218Table : List Erdos1011PriceWitness := [
  ⟨218, 2, 8, 6, 40⟩,
  ⟨218, 8, 8, 8, 40⟩,
  ⟨218, 10, 8, 8, 64⟩,
  ⟨218, 16, 8, 8, 40⟩,
  ⟨218, 18, 8, 8, 64⟩,
  ⟨218, 64, 8, 6, 40⟩,
  ⟨218, 66, 8, 8, 64⟩,
  ⟨218, 72, 8, 8, 64⟩,
  ⟨218, 74, 8, 8, 72⟩,
  ⟨218, 80, 8, 8, 64⟩,
  ⟨218, 82, 8, 8, 72⟩,
  ⟨218, 128, 8, 8, 40⟩,
  ⟨218, 130, 8, 8, 64⟩,
  ⟨218, 136, 6, 8, 64⟩,
  ⟨218, 138, 6, 8, 70⟩,
  ⟨218, 144, 6, 8, 64⟩,
  ⟨218, 146, 6, 8, 70⟩,
  ⟨218, 192, 8, 8, 64⟩,
  ⟨218, 194, 8, 8, 72⟩,
  ⟨218, 200, 6, 8, 70⟩,
  ⟨218, 202, 6, 8, 64⟩,
  ⟨218, 208, 6, 8, 70⟩,
  ⟨218, 210, 6, 8, 64⟩,
  ⟨219, 1, 8, 8, 48⟩,
  ⟨219, 2, 8, 6, 48⟩,
  ⟨219, 8, 8, 6, 48⟩,
  ⟨219, 9, 6, 8, 78⟩,
  ⟨219, 10, 8, 8, 80⟩,
  ⟨219, 16, 8, 6, 48⟩,
  ⟨219, 17, 6, 8, 78⟩,
  ⟨219, 18, 8, 8, 80⟩,
  ⟨219, 64, 8, 6, 48⟩,
  ⟨219, 66, 8, 8, 80⟩,
  ⟨219, 72, 8, 8, 80⟩,
  ⟨219, 74, 6, 8, 96⟩,
  ⟨219, 80, 8, 8, 80⟩,
  ⟨219, 82, 6, 8, 96⟩,
  ⟨219, 128, 8, 8, 48⟩,
  ⟨219, 129, 6, 8, 72⟩,
  ⟨219, 130, 6, 8, 78⟩,
  ⟨219, 136, 6, 8, 78⟩,
  ⟨219, 137, 6, 8, 84⟩,
  ⟨219, 138, 6, 8, 90⟩,
  ⟨219, 144, 6, 8, 78⟩,
  ⟨219, 145, 6, 8, 84⟩,
  ⟨219, 146, 6, 8, 90⟩,
  ⟨219, 192, 6, 8, 78⟩,
  ⟨219, 194, 6, 8, 90⟩,
  ⟨219, 200, 6, 8, 90⟩,
  ⟨219, 202, 6, 8, 90⟩,
  ⟨219, 208, 6, 8, 90⟩,
  ⟨219, 210, 6, 8, 90⟩,
  ⟨220, 4, 8, 8, 40⟩,
  ⟨220, 8, 8, 8, 40⟩,
  ⟨220, 16, 8, 8, 40⟩,
  ⟨220, 20, 8, 8, 64⟩,
  ⟨220, 64, 8, 6, 40⟩,
  ⟨220, 68, 8, 8, 64⟩,
  ⟨220, 72, 8, 8, 64⟩,
  ⟨220, 80, 8, 8, 64⟩,
  ⟨220, 84, 8, 8, 72⟩,
  ⟨220, 128, 8, 8, 40⟩,
  ⟨220, 132, 8, 8, 64⟩,
  ⟨220, 136, 8, 8, 64⟩,
  ⟨220, 144, 8, 8, 64⟩,
  ⟨220, 148, 8, 8, 72⟩,
  ⟨220, 192, 8, 8, 64⟩,
  ⟨220, 196, 8, 8, 72⟩,
  ⟨220, 200, 6, 8, 72⟩,
  ⟨220, 208, 8, 8, 72⟩,
  ⟨220, 212, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range218Keys : erdos1011PriceS10A4L7Range218Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range218Domain 218 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range218Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range218Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range218 {R J : Nat}
    (hR : 218 ≤ R ∧ R < 221) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range218Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range218Keys erdos1011PriceS10A4L7Range218Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range218
