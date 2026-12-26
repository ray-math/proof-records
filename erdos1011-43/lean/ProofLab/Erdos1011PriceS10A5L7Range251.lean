import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range251Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range251Table : List Erdos1011PriceWitness := [
  ⟨251, 1, 6, 6, 52⟩,
  ⟨251, 2, 6, 4, 52⟩,
  ⟨251, 8, 6, 4, 52⟩,
  ⟨251, 9, 6, 6, 84⟩,
  ⟨251, 10, 6, 6, 84⟩,
  ⟨251, 16, 6, 6, 52⟩,
  ⟨251, 17, 6, 8, 84⟩,
  ⟨251, 18, 6, 6, 84⟩,
  ⟨251, 32, 6, 6, 52⟩,
  ⟨251, 33, 6, 8, 84⟩,
  ⟨251, 34, 6, 6, 84⟩,
  ⟨251, 40, 6, 6, 84⟩,
  ⟨251, 41, 6, 8, 106⟩,
  ⟨251, 42, 6, 8, 106⟩,
  ⟨251, 64, 6, 6, 52⟩,
  ⟨251, 66, 6, 6, 84⟩,
  ⟨251, 72, 6, 6, 84⟩,
  ⟨251, 74, 6, 8, 106⟩,
  ⟨251, 80, 6, 8, 84⟩,
  ⟨251, 82, 6, 8, 106⟩,
  ⟨251, 128, 6, 6, 52⟩,
  ⟨251, 129, 6, 8, 84⟩,
  ⟨251, 130, 6, 6, 84⟩,
  ⟨251, 136, 6, 6, 84⟩,
  ⟨251, 137, 6, 8, 106⟩,
  ⟨251, 138, 6, 8, 106⟩,
  ⟨251, 144, 6, 8, 84⟩,
  ⟨251, 145, 4, 10, 102⟩,
  ⟨251, 146, 6, 8, 106⟩,
  ⟨251, 160, 6, 8, 84⟩,
  ⟨251, 161, 4, 10, 104⟩,
  ⟨251, 162, 6, 8, 106⟩,
  ⟨251, 168, 6, 8, 106⟩,
  ⟨251, 169, 4, 10, 112⟩,
  ⟨251, 170, 5, 10, 118⟩,
  ⟨251, 192, 6, 8, 84⟩,
  ⟨251, 194, 6, 8, 106⟩,
  ⟨251, 200, 6, 8, 106⟩,
  ⟨251, 202, 5, 10, 118⟩,
  ⟨251, 208, 4, 10, 104⟩,
  ⟨251, 210, 4, 10, 112⟩,
  ⟨252, 4, 8, 6, 48⟩,
  ⟨252, 8, 8, 8, 48⟩,
  ⟨252, 16, 8, 8, 48⟩,
  ⟨252, 20, 6, 8, 80⟩,
  ⟨252, 32, 8, 8, 48⟩,
  ⟨252, 36, 6, 8, 80⟩,
  ⟨252, 40, 6, 8, 80⟩,
  ⟨252, 64, 8, 6, 48⟩,
  ⟨252, 68, 6, 8, 80⟩,
  ⟨252, 72, 6, 8, 80⟩,
  ⟨252, 80, 6, 8, 80⟩,
  ⟨252, 84, 6, 8, 96⟩,
  ⟨252, 128, 8, 8, 48⟩,
  ⟨252, 132, 6, 8, 80⟩,
  ⟨252, 136, 6, 8, 80⟩,
  ⟨252, 144, 6, 8, 80⟩,
  ⟨252, 148, 6, 10, 94⟩,
  ⟨252, 160, 6, 8, 80⟩,
  ⟨252, 164, 6, 10, 94⟩,
  ⟨252, 168, 6, 10, 92⟩,
  ⟨252, 192, 6, 8, 80⟩,
  ⟨252, 196, 6, 8, 96⟩,
  ⟨252, 200, 6, 10, 94⟩,
  ⟨252, 208, 6, 10, 94⟩,
  ⟨252, 212, 6, 10, 96⟩]

theorem erdos1011PriceS10A5L7Range251Keys : erdos1011PriceS10A5L7Range251Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range251Domain 251 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range251Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range251Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range251 {R J : Nat}
    (hR : 251 ≤ R ∧ R < 253) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range251Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range251Keys erdos1011PriceS10A5L7Range251Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range251
