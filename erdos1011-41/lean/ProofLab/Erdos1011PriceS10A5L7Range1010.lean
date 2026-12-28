import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range1010Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range1010Table : List Erdos1011PriceWitness := [
  ⟨1010, 2, 6, 2, 40⟩,
  ⟨1010, 16, 6, 4, 42⟩,
  ⟨1010, 18, 4, 4, 66⟩,
  ⟨1010, 32, 6, 6, 42⟩,
  ⟨1010, 34, 4, 6, 66⟩,
  ⟨1010, 64, 6, 4, 40⟩,
  ⟨1010, 66, 4, 4, 68⟩,
  ⟨1010, 80, 4, 4, 68⟩,
  ⟨1010, 82, 4, 6, 82⟩,
  ⟨1010, 128, 6, 6, 42⟩,
  ⟨1010, 130, 4, 6, 66⟩,
  ⟨1010, 144, 4, 6, 66⟩,
  ⟨1010, 146, 4, 6, 80⟩,
  ⟨1010, 160, 4, 6, 66⟩,
  ⟨1010, 162, 4, 6, 82⟩,
  ⟨1010, 192, 4, 6, 66⟩,
  ⟨1010, 194, 4, 6, 82⟩,
  ⟨1010, 208, 4, 6, 82⟩,
  ⟨1010, 210, 4, 6, 92⟩,
  ⟨1010, 256, 6, 6, 42⟩,
  ⟨1010, 258, 4, 6, 66⟩,
  ⟨1010, 272, 4, 6, 66⟩,
  ⟨1010, 274, 4, 6, 80⟩,
  ⟨1010, 288, 4, 6, 66⟩,
  ⟨1010, 290, 4, 6, 82⟩,
  ⟨1010, 320, 4, 6, 66⟩,
  ⟨1010, 322, 4, 6, 82⟩,
  ⟨1010, 336, 4, 6, 82⟩,
  ⟨1010, 338, 4, 6, 92⟩,
  ⟨1010, 384, 4, 6, 66⟩,
  ⟨1010, 386, 4, 6, 82⟩,
  ⟨1010, 400, 4, 8, 82⟩,
  ⟨1010, 402, 4, 8, 90⟩,
  ⟨1010, 416, 4, 8, 82⟩,
  ⟨1010, 418, 3, 8, 92⟩,
  ⟨1010, 448, 4, 8, 82⟩,
  ⟨1010, 450, 4, 8, 92⟩,
  ⟨1010, 464, 4, 8, 92⟩,
  ⟨1010, 466, 4, 8, 96⟩,
  ⟨1010, 512, 6, 6, 42⟩,
  ⟨1010, 514, 4, 6, 66⟩,
  ⟨1010, 528, 4, 6, 66⟩,
  ⟨1010, 530, 4, 6, 80⟩,
  ⟨1010, 544, 4, 6, 66⟩,
  ⟨1010, 546, 4, 6, 82⟩,
  ⟨1010, 576, 4, 6, 66⟩,
  ⟨1010, 578, 4, 6, 82⟩,
  ⟨1010, 592, 4, 6, 82⟩,
  ⟨1010, 594, 4, 6, 92⟩,
  ⟨1010, 640, 4, 6, 66⟩,
  ⟨1010, 642, 4, 6, 82⟩,
  ⟨1010, 656, 4, 8, 82⟩,
  ⟨1010, 658, 4, 8, 90⟩,
  ⟨1010, 672, 4, 8, 82⟩,
  ⟨1010, 674, 3, 8, 92⟩,
  ⟨1010, 704, 4, 8, 82⟩,
  ⟨1010, 706, 4, 8, 92⟩,
  ⟨1010, 720, 4, 8, 92⟩,
  ⟨1010, 722, 4, 8, 96⟩,
  ⟨1010, 768, 4, 6, 66⟩,
  ⟨1010, 770, 4, 6, 82⟩,
  ⟨1010, 784, 4, 8, 82⟩,
  ⟨1010, 786, 4, 8, 90⟩,
  ⟨1010, 800, 4, 8, 82⟩,
  ⟨1010, 802, 3, 8, 92⟩,
  ⟨1010, 832, 4, 8, 82⟩,
  ⟨1010, 834, 4, 8, 92⟩,
  ⟨1010, 848, 4, 8, 92⟩,
  ⟨1010, 850, 4, 8, 96⟩,
  ⟨1010, 896, 3, 8, 81⟩,
  ⟨1010, 898, 2, 8, 90⟩,
  ⟨1010, 912, 2, 10, 88⟩,
  ⟨1010, 914, 0, 10, 86⟩,
  ⟨1010, 928, 2, 10, 82⟩,
  ⟨1010, 930, 2, 10, 84⟩,
  ⟨1010, 960, 2, 8, 90⟩,
  ⟨1010, 962, 0, 10, 92⟩,
  ⟨1010, 976, 2, 10, 88⟩]

theorem erdos1011PriceS10A5L7Range1010Keys : erdos1011PriceS10A5L7Range1010Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range1010Domain 1010 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range1010Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range1010Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range1010 {R J : Nat}
    (hR : 1010 ≤ R ∧ R < 1011) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range1010Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range1010Keys erdos1011PriceS10A5L7Range1010Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range1010
