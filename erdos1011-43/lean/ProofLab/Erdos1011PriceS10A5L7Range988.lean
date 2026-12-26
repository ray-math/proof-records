import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range988Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range988Table : List Erdos1011PriceWitness := [
  ⟨988, 4, 6, 4, 42⟩,
  ⟨988, 8, 6, 6, 42⟩,
  ⟨988, 16, 6, 4, 40⟩,
  ⟨988, 20, 4, 4, 68⟩,
  ⟨988, 64, 6, 2, 40⟩,
  ⟨988, 68, 4, 4, 66⟩,
  ⟨988, 72, 4, 6, 66⟩,
  ⟨988, 80, 4, 4, 68⟩,
  ⟨988, 84, 4, 6, 82⟩,
  ⟨988, 128, 6, 6, 42⟩,
  ⟨988, 132, 4, 6, 66⟩,
  ⟨988, 136, 4, 6, 66⟩,
  ⟨988, 144, 4, 6, 66⟩,
  ⟨988, 148, 4, 6, 82⟩,
  ⟨988, 192, 4, 6, 66⟩,
  ⟨988, 196, 4, 6, 80⟩,
  ⟨988, 200, 4, 6, 82⟩,
  ⟨988, 208, 4, 6, 82⟩,
  ⟨988, 212, 4, 6, 92⟩,
  ⟨988, 256, 6, 6, 42⟩,
  ⟨988, 260, 4, 6, 66⟩,
  ⟨988, 264, 4, 6, 66⟩,
  ⟨988, 272, 4, 6, 66⟩,
  ⟨988, 276, 4, 6, 82⟩,
  ⟨988, 320, 4, 6, 66⟩,
  ⟨988, 324, 4, 6, 80⟩,
  ⟨988, 328, 4, 6, 82⟩,
  ⟨988, 336, 4, 6, 82⟩,
  ⟨988, 340, 4, 6, 92⟩,
  ⟨988, 384, 4, 6, 66⟩,
  ⟨988, 388, 4, 8, 82⟩,
  ⟨988, 392, 4, 8, 82⟩,
  ⟨988, 400, 4, 8, 82⟩,
  ⟨988, 404, 4, 8, 92⟩,
  ⟨988, 448, 4, 6, 82⟩,
  ⟨988, 452, 4, 8, 90⟩,
  ⟨988, 456, 3, 8, 92⟩,
  ⟨988, 464, 4, 8, 92⟩,
  ⟨988, 468, 4, 8, 96⟩,
  ⟨988, 512, 6, 6, 42⟩,
  ⟨988, 516, 4, 6, 66⟩,
  ⟨988, 520, 4, 6, 66⟩,
  ⟨988, 528, 4, 6, 66⟩,
  ⟨988, 532, 4, 6, 82⟩,
  ⟨988, 576, 4, 6, 66⟩,
  ⟨988, 580, 4, 6, 80⟩,
  ⟨988, 584, 4, 6, 82⟩,
  ⟨988, 592, 4, 6, 82⟩,
  ⟨988, 596, 4, 6, 92⟩,
  ⟨988, 640, 4, 6, 66⟩,
  ⟨988, 644, 4, 8, 82⟩,
  ⟨988, 648, 4, 8, 82⟩,
  ⟨988, 656, 4, 8, 82⟩,
  ⟨988, 660, 4, 8, 92⟩,
  ⟨988, 704, 4, 6, 82⟩,
  ⟨988, 708, 4, 8, 90⟩,
  ⟨988, 712, 3, 8, 92⟩,
  ⟨988, 720, 4, 8, 92⟩,
  ⟨988, 724, 4, 8, 96⟩,
  ⟨988, 768, 4, 6, 66⟩,
  ⟨988, 772, 4, 8, 82⟩,
  ⟨988, 776, 4, 8, 82⟩,
  ⟨988, 784, 4, 8, 82⟩,
  ⟨988, 788, 4, 8, 92⟩,
  ⟨988, 832, 4, 6, 82⟩,
  ⟨988, 836, 4, 8, 90⟩,
  ⟨988, 840, 3, 8, 92⟩,
  ⟨988, 848, 4, 8, 92⟩,
  ⟨988, 852, 4, 8, 96⟩,
  ⟨988, 896, 3, 8, 81⟩,
  ⟨988, 900, 2, 10, 88⟩,
  ⟨988, 904, 2, 10, 82⟩,
  ⟨988, 912, 2, 8, 90⟩,
  ⟨988, 916, 2, 10, 88⟩,
  ⟨988, 960, 2, 8, 90⟩,
  ⟨988, 964, 0, 10, 86⟩,
  ⟨988, 968, 2, 10, 84⟩,
  ⟨988, 976, 0, 10, 92⟩]

theorem erdos1011PriceS10A5L7Range988Keys : erdos1011PriceS10A5L7Range988Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range988Domain 988 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range988Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range988Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range988 {R J : Nat}
    (hR : 988 ≤ R ∧ R < 989) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range988Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range988Keys erdos1011PriceS10A5L7Range988Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range988
