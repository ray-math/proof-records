import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range584Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range584Table : List Erdos1011PriceWitness := [
  ⟨584, 8, 10, 10, 30⟩,
  ⟨584, 64, 10, 10, 30⟩,
  ⟨584, 72, 10, 10, 40⟩,
  ⟨584, 512, 10, 10, 30⟩,
  ⟨584, 520, 10, 10, 40⟩,
  ⟨584, 576, 8, 10, 40⟩,
  ⟨584, 584, 0, 10, 30⟩,
  ⟨585, 1, 10, 8, 40⟩,
  ⟨585, 8, 10, 8, 40⟩,
  ⟨585, 9, 10, 10, 60⟩,
  ⟨585, 64, 10, 10, 40⟩,
  ⟨585, 65, 10, 10, 60⟩,
  ⟨585, 72, 10, 10, 60⟩,
  ⟨585, 73, 10, 10, 60⟩,
  ⟨585, 512, 10, 10, 40⟩,
  ⟨585, 513, 10, 10, 60⟩,
  ⟨585, 520, 10, 10, 60⟩,
  ⟨585, 521, 10, 10, 60⟩,
  ⟨585, 576, 8, 10, 56⟩,
  ⟨585, 577, 8, 10, 56⟩,
  ⟨585, 584, 8, 10, 56⟩,
  ⟨585, 585, 0, 10, 40⟩,
  ⟨586, 2, 10, 8, 40⟩,
  ⟨586, 8, 10, 8, 40⟩,
  ⟨586, 10, 10, 10, 60⟩,
  ⟨586, 64, 10, 10, 40⟩,
  ⟨586, 66, 10, 10, 60⟩,
  ⟨586, 72, 10, 10, 60⟩,
  ⟨586, 74, 10, 10, 60⟩,
  ⟨586, 512, 10, 10, 40⟩,
  ⟨586, 514, 10, 10, 60⟩,
  ⟨586, 520, 10, 10, 60⟩,
  ⟨586, 522, 10, 10, 60⟩,
  ⟨586, 576, 8, 10, 56⟩,
  ⟨586, 578, 8, 10, 56⟩,
  ⟨586, 584, 8, 10, 56⟩,
  ⟨586, 586, 0, 10, 40⟩,
  ⟨587, 1, 10, 8, 50⟩,
  ⟨587, 2, 10, 8, 50⟩,
  ⟨587, 8, 10, 6, 48⟩,
  ⟨587, 9, 10, 8, 80⟩,
  ⟨587, 10, 10, 8, 80⟩,
  ⟨587, 64, 10, 10, 50⟩,
  ⟨587, 65, 8, 10, 80⟩,
  ⟨587, 66, 8, 10, 80⟩,
  ⟨587, 72, 10, 10, 80⟩,
  ⟨587, 73, 8, 10, 90⟩,
  ⟨587, 74, 8, 10, 90⟩,
  ⟨587, 512, 10, 10, 50⟩,
  ⟨587, 513, 8, 10, 80⟩,
  ⟨587, 514, 8, 10, 80⟩,
  ⟨587, 520, 10, 10, 80⟩,
  ⟨587, 521, 8, 10, 90⟩,
  ⟨587, 522, 8, 10, 90⟩,
  ⟨587, 576, 8, 10, 72⟩,
  ⟨587, 577, 6, 10, 80⟩,
  ⟨587, 578, 6, 10, 80⟩,
  ⟨587, 584, 8, 10, 82⟩,
  ⟨587, 585, 8, 10, 74⟩,
  ⟨587, 586, 8, 10, 74⟩,
  ⟨588, 4, 10, 10, 40⟩,
  ⟨588, 8, 10, 10, 40⟩,
  ⟨588, 64, 10, 10, 40⟩,
  ⟨588, 68, 10, 10, 60⟩,
  ⟨588, 72, 10, 10, 60⟩,
  ⟨588, 512, 10, 10, 40⟩,
  ⟨588, 516, 10, 10, 60⟩,
  ⟨588, 520, 10, 10, 60⟩,
  ⟨588, 576, 8, 10, 60⟩,
  ⟨588, 580, 8, 10, 58⟩,
  ⟨588, 584, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L5Range584Keys : erdos1011PriceS10A5L5Range584Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range584Domain 584 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range584Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range584Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range584 {R J : Nat}
    (hR : 584 ≤ R ∧ R < 589) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range584Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range584Keys erdos1011PriceS10A5L5Range584Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range584
