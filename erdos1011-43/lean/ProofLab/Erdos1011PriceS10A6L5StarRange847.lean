import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange847Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange847Table : List Erdos1011PriceWitness := [
  ⟨847, 1, 6, 4, 52⟩,
  ⟨847, 2, 6, 6, 52⟩,
  ⟨847, 4, 6, 6, 52⟩,
  ⟨847, 5, 6, 6, 84⟩,
  ⟨847, 8, 6, 4, 52⟩,
  ⟨847, 9, 6, 6, 84⟩,
  ⟨847, 10, 6, 6, 84⟩,
  ⟨847, 64, 6, 6, 52⟩,
  ⟨847, 65, 6, 6, 84⟩,
  ⟨847, 66, 6, 8, 84⟩,
  ⟨847, 68, 6, 8, 84⟩,
  ⟨847, 69, 6, 8, 106⟩,
  ⟨847, 72, 6, 6, 84⟩,
  ⟨847, 73, 6, 8, 106⟩,
  ⟨847, 74, 6, 8, 106⟩,
  ⟨847, 256, 6, 6, 52⟩,
  ⟨847, 257, 6, 6, 84⟩,
  ⟨847, 258, 6, 8, 84⟩,
  ⟨847, 260, 6, 8, 84⟩,
  ⟨847, 261, 6, 8, 106⟩,
  ⟨847, 264, 6, 6, 84⟩,
  ⟨847, 265, 6, 8, 106⟩,
  ⟨847, 266, 6, 8, 106⟩,
  ⟨847, 320, 6, 8, 84⟩,
  ⟨847, 321, 6, 8, 106⟩,
  ⟨847, 322, 4, 10, 106⟩,
  ⟨847, 324, 4, 10, 106⟩,
  ⟨847, 325, 4, 10, 116⟩,
  ⟨847, 328, 6, 8, 106⟩,
  ⟨847, 329, 5, 10, 120⟩,
  ⟨847, 330, 4, 10, 116⟩,
  ⟨847, 512, 6, 6, 52⟩,
  ⟨847, 513, 6, 6, 84⟩,
  ⟨847, 514, 6, 8, 84⟩,
  ⟨847, 516, 6, 8, 84⟩,
  ⟨847, 517, 6, 8, 106⟩,
  ⟨847, 520, 6, 6, 84⟩,
  ⟨847, 521, 6, 8, 106⟩,
  ⟨847, 522, 6, 8, 106⟩,
  ⟨847, 576, 6, 8, 84⟩,
  ⟨847, 577, 6, 8, 106⟩,
  ⟨847, 578, 4, 10, 106⟩,
  ⟨847, 580, 4, 10, 106⟩,
  ⟨847, 581, 4, 10, 116⟩,
  ⟨847, 584, 6, 8, 106⟩,
  ⟨847, 585, 5, 10, 120⟩,
  ⟨847, 586, 4, 10, 116⟩,
  ⟨847, 768, 6, 8, 84⟩,
  ⟨847, 769, 6, 8, 106⟩,
  ⟨847, 770, 4, 10, 106⟩,
  ⟨847, 772, 4, 10, 106⟩,
  ⟨847, 773, 4, 10, 116⟩,
  ⟨847, 776, 6, 8, 106⟩,
  ⟨847, 777, 5, 10, 120⟩,
  ⟨847, 778, 4, 10, 116⟩,
  ⟨847, 832, 4, 10, 104⟩,
  ⟨847, 833, 4, 10, 114⟩,
  ⟨847, 834, 4, 12, 110⟩,
  ⟨847, 836, 4, 12, 110⟩,
  ⟨847, 837, 4, 12, 112⟩,
  ⟨847, 840, 4, 10, 114⟩,
  ⟨847, 841, 4, 12, 120⟩,
  ⟨847, 842, 4, 12, 112⟩,
  ⟨848, 16, 10, 8, 38⟩,
  ⟨848, 64, 10, 10, 40⟩,
  ⟨848, 80, 10, 10, 60⟩,
  ⟨848, 256, 10, 10, 40⟩,
  ⟨848, 272, 10, 10, 60⟩,
  ⟨848, 320, 8, 12, 62⟩,
  ⟨848, 336, 8, 12, 66⟩,
  ⟨848, 512, 10, 10, 40⟩,
  ⟨848, 528, 10, 10, 60⟩,
  ⟨848, 576, 8, 12, 62⟩,
  ⟨848, 592, 8, 12, 66⟩,
  ⟨848, 768, 8, 12, 62⟩,
  ⟨848, 784, 8, 12, 66⟩,
  ⟨848, 832, 6, 12, 58⟩,
  ⟨848, 848, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange847Keys : erdos1011PriceS10A6L5StarRange847Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange847Domain 847 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange847Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange847Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange847 {R J : Nat}
    (hR : 847 ≤ R ∧ R < 849) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange847Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange847Keys erdos1011PriceS10A6L5StarRange847Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange847
