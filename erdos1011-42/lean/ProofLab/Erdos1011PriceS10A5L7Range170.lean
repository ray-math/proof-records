import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range170Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range170Table : List Erdos1011PriceWitness := [
  ⟨170, 2, 10, 8, 40⟩,
  ⟨170, 8, 10, 8, 38⟩,
  ⟨170, 10, 10, 8, 60⟩,
  ⟨170, 32, 10, 8, 40⟩,
  ⟨170, 34, 10, 8, 60⟩,
  ⟨170, 40, 10, 8, 60⟩,
  ⟨170, 42, 10, 10, 60⟩,
  ⟨170, 128, 8, 10, 38⟩,
  ⟨170, 130, 8, 10, 54⟩,
  ⟨170, 136, 8, 10, 56⟩,
  ⟨170, 138, 8, 10, 56⟩,
  ⟨170, 160, 8, 10, 54⟩,
  ⟨170, 162, 6, 10, 52⟩,
  ⟨170, 168, 8, 10, 56⟩,
  ⟨170, 170, 0, 10, 40⟩,
  ⟨171, 1, 10, 8, 50⟩,
  ⟨171, 2, 10, 8, 50⟩,
  ⟨171, 8, 10, 6, 48⟩,
  ⟨171, 9, 8, 8, 78⟩,
  ⟨171, 10, 8, 8, 80⟩,
  ⟨171, 32, 10, 6, 48⟩,
  ⟨171, 33, 8, 8, 80⟩,
  ⟨171, 34, 8, 8, 78⟩,
  ⟨171, 40, 10, 8, 76⟩,
  ⟨171, 41, 8, 8, 90⟩,
  ⟨171, 42, 8, 8, 90⟩,
  ⟨171, 128, 8, 10, 46⟩,
  ⟨171, 129, 8, 10, 70⟩,
  ⟨171, 130, 8, 10, 70⟩,
  ⟨171, 136, 8, 10, 72⟩,
  ⟨171, 137, 6, 10, 80⟩,
  ⟨171, 138, 6, 10, 80⟩,
  ⟨171, 160, 8, 10, 72⟩,
  ⟨171, 161, 6, 10, 80⟩,
  ⟨171, 162, 6, 10, 80⟩,
  ⟨171, 168, 8, 10, 82⟩,
  ⟨171, 169, 8, 10, 74⟩,
  ⟨171, 170, 8, 10, 74⟩,
  ⟨172, 4, 10, 10, 40⟩,
  ⟨172, 8, 10, 8, 40⟩,
  ⟨172, 32, 10, 8, 38⟩,
  ⟨172, 36, 10, 10, 60⟩,
  ⟨172, 40, 10, 10, 60⟩,
  ⟨172, 128, 8, 10, 40⟩,
  ⟨172, 132, 8, 10, 54⟩,
  ⟨172, 136, 8, 10, 56⟩,
  ⟨172, 160, 8, 10, 58⟩,
  ⟨172, 164, 8, 10, 56⟩,
  ⟨172, 168, 8, 10, 58⟩,
  ⟨173, 1, 10, 6, 48⟩,
  ⟨173, 4, 10, 8, 50⟩,
  ⟨173, 5, 8, 8, 80⟩,
  ⟨173, 8, 10, 8, 50⟩,
  ⟨173, 9, 8, 8, 78⟩,
  ⟨173, 32, 10, 6, 48⟩,
  ⟨173, 33, 10, 8, 76⟩,
  ⟨173, 36, 8, 8, 78⟩,
  ⟨173, 37, 8, 8, 90⟩,
  ⟨173, 40, 8, 8, 80⟩,
  ⟨173, 41, 8, 8, 90⟩,
  ⟨173, 128, 8, 10, 46⟩,
  ⟨173, 129, 8, 10, 72⟩,
  ⟨173, 132, 8, 10, 70⟩,
  ⟨173, 133, 6, 10, 80⟩,
  ⟨173, 136, 8, 10, 70⟩,
  ⟨173, 137, 6, 10, 80⟩,
  ⟨173, 160, 8, 10, 72⟩,
  ⟨173, 161, 8, 10, 82⟩,
  ⟨173, 164, 6, 10, 80⟩,
  ⟨173, 165, 8, 10, 74⟩,
  ⟨173, 168, 6, 10, 80⟩,
  ⟨173, 169, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L7Range170Keys : erdos1011PriceS10A5L7Range170Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range170Domain 170 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range170Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range170Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range170 {R J : Nat}
    (hR : 170 ≤ R ∧ R < 174) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range170Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range170Keys erdos1011PriceS10A5L7Range170Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range170
