import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range218Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range218Table : List Erdos1011PriceWitness := [
  ⟨218, 2, 10, 6, 48⟩,
  ⟨218, 8, 10, 8, 50⟩,
  ⟨218, 10, 8, 8, 80⟩,
  ⟨218, 16, 10, 8, 50⟩,
  ⟨218, 18, 8, 8, 78⟩,
  ⟨218, 64, 10, 6, 48⟩,
  ⟨218, 66, 10, 8, 76⟩,
  ⟨218, 72, 8, 8, 78⟩,
  ⟨218, 74, 8, 8, 90⟩,
  ⟨218, 80, 8, 8, 80⟩,
  ⟨218, 82, 8, 8, 90⟩,
  ⟨218, 128, 8, 10, 46⟩,
  ⟨218, 130, 8, 10, 72⟩,
  ⟨218, 136, 8, 10, 70⟩,
  ⟨218, 138, 6, 10, 80⟩,
  ⟨218, 144, 8, 10, 70⟩,
  ⟨218, 146, 6, 10, 80⟩,
  ⟨218, 192, 8, 10, 72⟩,
  ⟨218, 194, 8, 10, 82⟩,
  ⟨218, 200, 6, 10, 80⟩,
  ⟨218, 202, 8, 10, 74⟩,
  ⟨218, 208, 6, 10, 80⟩,
  ⟨218, 210, 8, 10, 74⟩,
  ⟨219, 1, 8, 8, 52⟩,
  ⟨219, 2, 8, 6, 52⟩,
  ⟨219, 8, 8, 6, 52⟩,
  ⟨219, 9, 6, 8, 86⟩,
  ⟨219, 10, 8, 8, 86⟩,
  ⟨219, 16, 8, 6, 52⟩,
  ⟨219, 17, 6, 8, 86⟩,
  ⟨219, 18, 8, 8, 84⟩,
  ⟨219, 64, 8, 6, 52⟩,
  ⟨219, 66, 8, 8, 84⟩,
  ⟨219, 72, 8, 8, 84⟩,
  ⟨219, 74, 8, 8, 104⟩,
  ⟨219, 80, 8, 8, 86⟩,
  ⟨219, 82, 8, 8, 104⟩,
  ⟨219, 128, 8, 8, 52⟩,
  ⟨219, 129, 6, 10, 76⟩,
  ⟨219, 130, 6, 8, 86⟩,
  ⟨219, 136, 6, 8, 86⟩,
  ⟨219, 137, 6, 10, 90⟩,
  ⟨219, 138, 6, 10, 100⟩,
  ⟨219, 144, 6, 8, 86⟩,
  ⟨219, 145, 6, 10, 90⟩,
  ⟨219, 146, 6, 10, 100⟩,
  ⟨219, 192, 6, 8, 86⟩,
  ⟨219, 194, 6, 10, 100⟩,
  ⟨219, 200, 6, 10, 100⟩,
  ⟨219, 202, 6, 10, 102⟩,
  ⟨219, 208, 6, 10, 100⟩,
  ⟨219, 210, 6, 10, 102⟩,
  ⟨220, 4, 8, 8, 50⟩,
  ⟨220, 8, 8, 10, 48⟩,
  ⟨220, 16, 10, 8, 48⟩,
  ⟨220, 20, 8, 8, 76⟩,
  ⟨220, 64, 10, 6, 48⟩,
  ⟨220, 68, 8, 8, 74⟩,
  ⟨220, 72, 8, 10, 74⟩,
  ⟨220, 80, 8, 8, 76⟩,
  ⟨220, 84, 8, 10, 86⟩,
  ⟨220, 128, 8, 10, 48⟩,
  ⟨220, 132, 8, 10, 72⟩,
  ⟨220, 136, 8, 10, 70⟩,
  ⟨220, 144, 8, 10, 74⟩,
  ⟨220, 148, 8, 10, 82⟩,
  ⟨220, 192, 8, 10, 74⟩,
  ⟨220, 196, 8, 10, 82⟩,
  ⟨220, 200, 8, 10, 80⟩,
  ⟨220, 208, 8, 10, 84⟩,
  ⟨220, 212, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L7Range218Keys : erdos1011PriceS10A5L7Range218Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range218Domain 218 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range218Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range218Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range218 {R J : Nat}
    (hR : 218 ≤ R ∧ R < 221) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range218Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range218Keys erdos1011PriceS10A5L7Range218Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range218
