import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range979Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range979Table : List Erdos1011PriceWitness := [
  ⟨979, 1, 6, 6, 42⟩,
  ⟨979, 2, 6, 4, 42⟩,
  ⟨979, 16, 6, 2, 40⟩,
  ⟨979, 17, 4, 6, 66⟩,
  ⟨979, 18, 4, 4, 66⟩,
  ⟨979, 64, 6, 4, 40⟩,
  ⟨979, 66, 4, 4, 68⟩,
  ⟨979, 80, 4, 4, 68⟩,
  ⟨979, 82, 4, 6, 82⟩,
  ⟨979, 128, 6, 6, 42⟩,
  ⟨979, 129, 4, 6, 66⟩,
  ⟨979, 130, 4, 6, 66⟩,
  ⟨979, 144, 4, 6, 66⟩,
  ⟨979, 145, 4, 6, 82⟩,
  ⟨979, 146, 4, 6, 80⟩,
  ⟨979, 192, 4, 6, 66⟩,
  ⟨979, 194, 4, 6, 82⟩,
  ⟨979, 208, 4, 6, 82⟩,
  ⟨979, 210, 4, 6, 92⟩,
  ⟨979, 256, 6, 6, 42⟩,
  ⟨979, 257, 4, 6, 66⟩,
  ⟨979, 258, 4, 6, 66⟩,
  ⟨979, 272, 4, 6, 66⟩,
  ⟨979, 273, 4, 6, 82⟩,
  ⟨979, 274, 4, 6, 80⟩,
  ⟨979, 320, 4, 6, 66⟩,
  ⟨979, 322, 4, 6, 82⟩,
  ⟨979, 336, 4, 6, 82⟩,
  ⟨979, 338, 4, 6, 92⟩,
  ⟨979, 384, 4, 6, 66⟩,
  ⟨979, 385, 4, 8, 82⟩,
  ⟨979, 386, 4, 8, 82⟩,
  ⟨979, 400, 4, 6, 82⟩,
  ⟨979, 401, 3, 8, 92⟩,
  ⟨979, 402, 4, 8, 90⟩,
  ⟨979, 448, 4, 8, 82⟩,
  ⟨979, 450, 4, 8, 92⟩,
  ⟨979, 464, 4, 8, 92⟩,
  ⟨979, 466, 4, 8, 96⟩,
  ⟨979, 512, 6, 6, 42⟩,
  ⟨979, 513, 4, 6, 66⟩,
  ⟨979, 514, 4, 6, 66⟩,
  ⟨979, 528, 4, 6, 66⟩,
  ⟨979, 529, 4, 6, 82⟩,
  ⟨979, 530, 4, 6, 80⟩,
  ⟨979, 576, 4, 6, 66⟩,
  ⟨979, 578, 4, 6, 82⟩,
  ⟨979, 592, 4, 6, 82⟩,
  ⟨979, 594, 4, 6, 92⟩,
  ⟨979, 640, 4, 6, 66⟩,
  ⟨979, 641, 4, 8, 82⟩,
  ⟨979, 642, 4, 8, 82⟩,
  ⟨979, 656, 4, 6, 82⟩,
  ⟨979, 657, 3, 8, 92⟩,
  ⟨979, 658, 4, 8, 90⟩,
  ⟨979, 704, 4, 8, 82⟩,
  ⟨979, 706, 4, 8, 92⟩,
  ⟨979, 720, 4, 8, 92⟩,
  ⟨979, 722, 4, 8, 96⟩,
  ⟨979, 768, 4, 6, 66⟩,
  ⟨979, 769, 4, 8, 82⟩,
  ⟨979, 770, 4, 8, 82⟩,
  ⟨979, 784, 4, 6, 82⟩,
  ⟨979, 785, 3, 8, 92⟩,
  ⟨979, 786, 4, 8, 90⟩,
  ⟨979, 832, 4, 8, 82⟩,
  ⟨979, 834, 4, 8, 92⟩,
  ⟨979, 848, 4, 8, 92⟩,
  ⟨979, 850, 4, 8, 96⟩,
  ⟨979, 896, 3, 8, 81⟩,
  ⟨979, 897, 2, 10, 82⟩,
  ⟨979, 898, 2, 10, 88⟩,
  ⟨979, 912, 2, 8, 90⟩,
  ⟨979, 913, 2, 10, 84⟩,
  ⟨979, 914, 0, 10, 86⟩,
  ⟨979, 960, 2, 8, 90⟩,
  ⟨979, 962, 2, 10, 88⟩,
  ⟨979, 976, 0, 10, 92⟩]

theorem erdos1011PriceS10A5L7Range979Keys : erdos1011PriceS10A5L7Range979Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range979Domain 979 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range979Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range979Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range979 {R J : Nat}
    (hR : 979 ≤ R ∧ R < 980) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range979Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range979Keys erdos1011PriceS10A5L7Range979Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range979
