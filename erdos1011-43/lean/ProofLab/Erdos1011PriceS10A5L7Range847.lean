import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range847Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range847Table : List Erdos1011PriceWitness := [
  ⟨847, 1, 6, 6, 42⟩,
  ⟨847, 2, 6, 6, 42⟩,
  ⟨847, 4, 6, 6, 42⟩,
  ⟨847, 5, 4, 6, 72⟩,
  ⟨847, 8, 6, 4, 42⟩,
  ⟨847, 9, 4, 6, 72⟩,
  ⟨847, 10, 4, 6, 72⟩,
  ⟨847, 64, 6, 4, 42⟩,
  ⟨847, 66, 4, 6, 72⟩,
  ⟨847, 68, 4, 6, 72⟩,
  ⟨847, 72, 4, 6, 72⟩,
  ⟨847, 74, 4, 6, 88⟩,
  ⟨847, 256, 6, 6, 42⟩,
  ⟨847, 257, 4, 6, 72⟩,
  ⟨847, 258, 4, 6, 72⟩,
  ⟨847, 260, 4, 6, 72⟩,
  ⟨847, 261, 4, 8, 88⟩,
  ⟨847, 264, 4, 6, 72⟩,
  ⟨847, 265, 4, 8, 88⟩,
  ⟨847, 266, 4, 8, 88⟩,
  ⟨847, 320, 4, 6, 72⟩,
  ⟨847, 322, 4, 8, 88⟩,
  ⟨847, 324, 4, 8, 88⟩,
  ⟨847, 328, 4, 6, 88⟩,
  ⟨847, 330, 4, 8, 98⟩,
  ⟨847, 512, 6, 6, 42⟩,
  ⟨847, 513, 4, 6, 72⟩,
  ⟨847, 514, 4, 6, 72⟩,
  ⟨847, 516, 4, 6, 72⟩,
  ⟨847, 517, 4, 8, 88⟩,
  ⟨847, 520, 4, 6, 72⟩,
  ⟨847, 521, 4, 8, 88⟩,
  ⟨847, 522, 4, 8, 88⟩,
  ⟨847, 576, 4, 6, 72⟩,
  ⟨847, 578, 4, 8, 88⟩,
  ⟨847, 580, 4, 8, 88⟩,
  ⟨847, 584, 4, 6, 88⟩,
  ⟨847, 586, 4, 8, 98⟩,
  ⟨847, 768, 4, 6, 72⟩,
  ⟨847, 769, 4, 8, 88⟩,
  ⟨847, 770, 4, 8, 88⟩,
  ⟨847, 772, 4, 8, 88⟩,
  ⟨847, 773, 4, 10, 96⟩,
  ⟨847, 776, 4, 8, 88⟩,
  ⟨847, 777, 4, 10, 98⟩,
  ⟨847, 778, 4, 10, 98⟩,
  ⟨847, 832, 4, 8, 88⟩,
  ⟨847, 834, 4, 10, 98⟩,
  ⟨847, 836, 4, 10, 98⟩,
  ⟨847, 840, 4, 8, 98⟩,
  ⟨847, 842, 4, 10, 98⟩,
  ⟨848, 16, 10, 6, 38⟩,
  ⟨848, 64, 10, 6, 38⟩,
  ⟨848, 80, 10, 8, 56⟩,
  ⟨848, 256, 8, 10, 40⟩,
  ⟨848, 272, 8, 10, 58⟩,
  ⟨848, 320, 8, 10, 58⟩,
  ⟨848, 336, 8, 10, 60⟩,
  ⟨848, 512, 8, 10, 40⟩,
  ⟨848, 528, 8, 10, 58⟩,
  ⟨848, 576, 8, 10, 58⟩,
  ⟨848, 592, 8, 10, 60⟩,
  ⟨848, 768, 6, 10, 48⟩,
  ⟨848, 784, 6, 10, 50⟩,
  ⟨848, 832, 6, 10, 50⟩,
  ⟨848, 848, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range847Keys : erdos1011PriceS10A5L7Range847Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range847Domain 847 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range847Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range847Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range847 {R J : Nat}
    (hR : 847 ≤ R ∧ R < 849) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range847Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range847Keys erdos1011PriceS10A5L7Range847Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range847
