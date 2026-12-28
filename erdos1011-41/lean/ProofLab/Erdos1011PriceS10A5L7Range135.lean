import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range135Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range135Table : List Erdos1011PriceWitness := [
  ⟨135, 1, 10, 8, 40⟩,
  ⟨135, 2, 10, 10, 40⟩,
  ⟨135, 4, 10, 8, 40⟩,
  ⟨135, 5, 10, 10, 60⟩,
  ⟨135, 128, 10, 10, 40⟩,
  ⟨135, 129, 8, 10, 60⟩,
  ⟨135, 130, 8, 10, 56⟩,
  ⟨135, 132, 8, 10, 60⟩,
  ⟨135, 133, 8, 10, 60⟩,
  ⟨136, 8, 10, 10, 20⟩,
  ⟨136, 128, 10, 10, 20⟩,
  ⟨136, 136, 0, 10, 20⟩,
  ⟨137, 1, 10, 10, 30⟩,
  ⟨137, 8, 10, 10, 30⟩,
  ⟨137, 9, 10, 10, 40⟩,
  ⟨137, 128, 10, 10, 30⟩,
  ⟨137, 129, 8, 10, 40⟩,
  ⟨137, 136, 8, 10, 40⟩,
  ⟨137, 137, 0, 10, 30⟩,
  ⟨138, 2, 10, 8, 30⟩,
  ⟨138, 8, 10, 8, 30⟩,
  ⟨138, 10, 10, 10, 40⟩,
  ⟨138, 128, 8, 10, 30⟩,
  ⟨138, 130, 8, 10, 38⟩,
  ⟨138, 136, 8, 10, 38⟩,
  ⟨138, 138, 0, 10, 30⟩,
  ⟨139, 1, 10, 10, 40⟩,
  ⟨139, 2, 10, 8, 40⟩,
  ⟨139, 8, 10, 8, 38⟩,
  ⟨139, 9, 10, 10, 60⟩,
  ⟨139, 10, 10, 10, 60⟩,
  ⟨139, 128, 8, 10, 40⟩,
  ⟨139, 129, 8, 10, 54⟩,
  ⟨139, 130, 8, 10, 56⟩,
  ⟨139, 136, 8, 10, 58⟩,
  ⟨139, 137, 8, 10, 56⟩,
  ⟨139, 138, 8, 10, 58⟩,
  ⟨140, 4, 10, 10, 30⟩,
  ⟨140, 8, 10, 10, 30⟩,
  ⟨140, 128, 10, 10, 30⟩,
  ⟨140, 132, 10, 10, 40⟩,
  ⟨140, 136, 10, 10, 40⟩,
  ⟨141, 1, 10, 8, 38⟩,
  ⟨141, 4, 10, 8, 40⟩,
  ⟨141, 5, 10, 10, 60⟩,
  ⟨141, 8, 10, 10, 40⟩,
  ⟨141, 9, 10, 10, 60⟩,
  ⟨141, 128, 8, 10, 40⟩,
  ⟨141, 129, 8, 10, 58⟩,
  ⟨141, 132, 8, 10, 56⟩,
  ⟨141, 133, 8, 10, 58⟩,
  ⟨141, 136, 8, 10, 54⟩,
  ⟨141, 137, 8, 10, 56⟩,
  ⟨142, 2, 10, 8, 40⟩,
  ⟨142, 4, 10, 10, 40⟩,
  ⟨142, 8, 10, 8, 40⟩,
  ⟨142, 10, 10, 10, 60⟩,
  ⟨142, 128, 10, 10, 40⟩,
  ⟨142, 130, 8, 10, 60⟩,
  ⟨142, 132, 8, 10, 56⟩,
  ⟨142, 136, 8, 10, 60⟩,
  ⟨142, 138, 8, 10, 60⟩,
  ⟨143, 1, 8, 8, 46⟩,
  ⟨143, 2, 8, 8, 46⟩,
  ⟨143, 4, 8, 8, 46⟩,
  ⟨143, 5, 8, 10, 72⟩,
  ⟨143, 8, 8, 8, 46⟩,
  ⟨143, 9, 8, 8, 72⟩,
  ⟨143, 10, 8, 10, 72⟩,
  ⟨143, 128, 8, 8, 46⟩,
  ⟨143, 129, 8, 10, 72⟩,
  ⟨143, 130, 8, 10, 70⟩,
  ⟨143, 132, 8, 10, 70⟩,
  ⟨143, 133, 8, 10, 80⟩,
  ⟨143, 136, 8, 10, 72⟩,
  ⟨143, 137, 8, 10, 82⟩,
  ⟨143, 138, 8, 10, 80⟩,
  ⟨144, 16, 10, 10, 20⟩,
  ⟨144, 128, 10, 10, 20⟩,
  ⟨144, 144, 0, 10, 20⟩]

theorem erdos1011PriceS10A5L7Range135Keys : erdos1011PriceS10A5L7Range135Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range135Domain 135 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range135Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range135Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range135 {R J : Nat}
    (hR : 135 ≤ R ∧ R < 145) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range135Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range135Keys erdos1011PriceS10A5L7Range135Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range135
