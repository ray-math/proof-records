import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range600Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range600Table : List Erdos1011PriceWitness := [
  ⟨600, 8, 10, 10, 40⟩,
  ⟨600, 16, 10, 10, 40⟩,
  ⟨600, 64, 10, 10, 40⟩,
  ⟨600, 72, 10, 10, 60⟩,
  ⟨600, 80, 10, 10, 60⟩,
  ⟨600, 512, 10, 10, 40⟩,
  ⟨600, 520, 10, 10, 60⟩,
  ⟨600, 528, 10, 10, 60⟩,
  ⟨600, 576, 8, 10, 60⟩,
  ⟨600, 584, 8, 10, 58⟩,
  ⟨600, 592, 8, 10, 58⟩,
  ⟨601, 1, 10, 8, 50⟩,
  ⟨601, 8, 10, 8, 50⟩,
  ⟨601, 9, 8, 10, 80⟩,
  ⟨601, 16, 10, 10, 50⟩,
  ⟨601, 64, 10, 10, 50⟩,
  ⟨601, 65, 8, 10, 78⟩,
  ⟨601, 72, 8, 10, 78⟩,
  ⟨601, 73, 8, 10, 86⟩,
  ⟨601, 80, 8, 10, 76⟩,
  ⟨601, 512, 10, 10, 50⟩,
  ⟨601, 513, 8, 10, 78⟩,
  ⟨601, 520, 8, 10, 78⟩,
  ⟨601, 521, 8, 10, 86⟩,
  ⟨601, 528, 8, 10, 76⟩,
  ⟨601, 576, 8, 10, 76⟩,
  ⟨601, 577, 8, 10, 84⟩,
  ⟨601, 584, 8, 10, 84⟩,
  ⟨601, 585, 8, 10, 76⟩,
  ⟨601, 592, 8, 10, 82⟩,
  ⟨602, 2, 10, 6, 48⟩,
  ⟨602, 8, 10, 8, 50⟩,
  ⟨602, 10, 10, 8, 80⟩,
  ⟨602, 16, 10, 8, 50⟩,
  ⟨602, 18, 10, 8, 80⟩,
  ⟨602, 64, 10, 10, 50⟩,
  ⟨602, 66, 10, 10, 80⟩,
  ⟨602, 72, 8, 10, 80⟩,
  ⟨602, 74, 8, 10, 90⟩,
  ⟨602, 80, 8, 10, 80⟩,
  ⟨602, 82, 8, 10, 90⟩,
  ⟨602, 512, 10, 10, 50⟩,
  ⟨602, 514, 10, 10, 80⟩,
  ⟨602, 520, 8, 10, 80⟩,
  ⟨602, 522, 8, 10, 90⟩,
  ⟨602, 528, 8, 10, 80⟩,
  ⟨602, 530, 8, 10, 90⟩,
  ⟨602, 576, 8, 10, 72⟩,
  ⟨602, 578, 8, 10, 82⟩,
  ⟨602, 584, 6, 10, 80⟩,
  ⟨602, 586, 8, 10, 74⟩,
  ⟨602, 592, 6, 10, 80⟩,
  ⟨602, 594, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range600Keys : erdos1011PriceS10A5L5Range600Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range600Domain 600 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range600Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range600Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range600 {R J : Nat}
    (hR : 600 ≤ R ∧ R < 603) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range600Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range600Keys erdos1011PriceS10A5L5Range600Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range600
