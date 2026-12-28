import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range664Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range664Table : List Erdos1011PriceWitness := [
  ⟨664, 8, 10, 10, 40⟩,
  ⟨664, 16, 10, 10, 40⟩,
  ⟨664, 128, 10, 10, 40⟩,
  ⟨664, 136, 10, 10, 60⟩,
  ⟨664, 144, 10, 10, 60⟩,
  ⟨664, 512, 10, 10, 40⟩,
  ⟨664, 520, 10, 10, 60⟩,
  ⟨664, 528, 10, 10, 60⟩,
  ⟨664, 640, 8, 10, 60⟩,
  ⟨664, 648, 8, 10, 58⟩,
  ⟨664, 656, 8, 10, 58⟩,
  ⟨665, 1, 10, 8, 50⟩,
  ⟨665, 8, 10, 8, 50⟩,
  ⟨665, 9, 8, 10, 80⟩,
  ⟨665, 16, 10, 10, 50⟩,
  ⟨665, 128, 10, 10, 50⟩,
  ⟨665, 129, 8, 10, 78⟩,
  ⟨665, 136, 8, 10, 78⟩,
  ⟨665, 137, 8, 10, 86⟩,
  ⟨665, 144, 8, 10, 76⟩,
  ⟨665, 512, 10, 10, 50⟩,
  ⟨665, 513, 8, 10, 78⟩,
  ⟨665, 520, 8, 10, 78⟩,
  ⟨665, 521, 8, 10, 86⟩,
  ⟨665, 528, 8, 10, 76⟩,
  ⟨665, 640, 8, 10, 76⟩,
  ⟨665, 641, 8, 10, 84⟩,
  ⟨665, 648, 8, 10, 84⟩,
  ⟨665, 649, 8, 10, 76⟩,
  ⟨665, 656, 8, 10, 82⟩,
  ⟨666, 2, 10, 6, 48⟩,
  ⟨666, 8, 10, 8, 50⟩,
  ⟨666, 10, 10, 8, 80⟩,
  ⟨666, 16, 10, 8, 50⟩,
  ⟨666, 18, 10, 8, 80⟩,
  ⟨666, 128, 10, 10, 50⟩,
  ⟨666, 130, 10, 10, 80⟩,
  ⟨666, 136, 8, 10, 80⟩,
  ⟨666, 138, 8, 10, 90⟩,
  ⟨666, 144, 8, 10, 80⟩,
  ⟨666, 146, 8, 10, 90⟩,
  ⟨666, 512, 10, 10, 50⟩,
  ⟨666, 514, 10, 10, 80⟩,
  ⟨666, 520, 8, 10, 80⟩,
  ⟨666, 522, 8, 10, 90⟩,
  ⟨666, 528, 8, 10, 80⟩,
  ⟨666, 530, 8, 10, 90⟩,
  ⟨666, 640, 8, 10, 72⟩,
  ⟨666, 642, 8, 10, 82⟩,
  ⟨666, 648, 6, 10, 80⟩,
  ⟨666, 650, 8, 10, 74⟩,
  ⟨666, 656, 6, 10, 80⟩,
  ⟨666, 658, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range664Keys : erdos1011PriceS10A5L5Range664Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range664Domain 664 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range664Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range664Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range664 {R J : Nat}
    (hR : 664 ≤ R ∧ R < 667) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range664Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range664Keys erdos1011PriceS10A5L5Range664Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range664
