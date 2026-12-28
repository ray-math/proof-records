import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range792Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range792Table : List Erdos1011PriceWitness := [
  ⟨792, 8, 10, 10, 40⟩,
  ⟨792, 16, 10, 10, 40⟩,
  ⟨792, 256, 10, 10, 40⟩,
  ⟨792, 264, 10, 10, 60⟩,
  ⟨792, 272, 10, 10, 60⟩,
  ⟨792, 512, 10, 10, 40⟩,
  ⟨792, 520, 10, 10, 60⟩,
  ⟨792, 528, 10, 10, 60⟩,
  ⟨792, 768, 8, 10, 60⟩,
  ⟨792, 776, 8, 10, 58⟩,
  ⟨792, 784, 8, 10, 58⟩,
  ⟨793, 1, 10, 8, 50⟩,
  ⟨793, 8, 10, 8, 50⟩,
  ⟨793, 9, 8, 10, 80⟩,
  ⟨793, 16, 10, 10, 50⟩,
  ⟨793, 256, 10, 10, 50⟩,
  ⟨793, 257, 8, 10, 78⟩,
  ⟨793, 264, 8, 10, 78⟩,
  ⟨793, 265, 8, 10, 86⟩,
  ⟨793, 272, 8, 10, 76⟩,
  ⟨793, 512, 10, 10, 50⟩,
  ⟨793, 513, 8, 10, 78⟩,
  ⟨793, 520, 8, 10, 78⟩,
  ⟨793, 521, 8, 10, 86⟩,
  ⟨793, 528, 8, 10, 76⟩,
  ⟨793, 768, 8, 10, 76⟩,
  ⟨793, 769, 8, 10, 84⟩,
  ⟨793, 776, 8, 10, 84⟩,
  ⟨793, 777, 8, 10, 76⟩,
  ⟨793, 784, 8, 10, 82⟩,
  ⟨794, 2, 10, 6, 48⟩,
  ⟨794, 8, 10, 8, 50⟩,
  ⟨794, 10, 10, 8, 80⟩,
  ⟨794, 16, 10, 8, 50⟩,
  ⟨794, 18, 10, 8, 80⟩,
  ⟨794, 256, 10, 10, 50⟩,
  ⟨794, 258, 10, 10, 80⟩,
  ⟨794, 264, 8, 10, 80⟩,
  ⟨794, 266, 8, 10, 90⟩,
  ⟨794, 272, 8, 10, 80⟩,
  ⟨794, 274, 8, 10, 90⟩,
  ⟨794, 512, 10, 10, 50⟩,
  ⟨794, 514, 10, 10, 80⟩,
  ⟨794, 520, 8, 10, 80⟩,
  ⟨794, 522, 8, 10, 90⟩,
  ⟨794, 528, 8, 10, 80⟩,
  ⟨794, 530, 8, 10, 90⟩,
  ⟨794, 768, 8, 10, 72⟩,
  ⟨794, 770, 8, 10, 82⟩,
  ⟨794, 776, 6, 10, 80⟩,
  ⟨794, 778, 8, 10, 74⟩,
  ⟨794, 784, 6, 10, 80⟩,
  ⟨794, 786, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range792Keys : erdos1011PriceS10A5L5Range792Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range792Domain 792 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range792Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range792Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range792 {R J : Nat}
    (hR : 792 ≤ R ∧ R < 795) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range792Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range792Keys erdos1011PriceS10A5L5Range792Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range792
