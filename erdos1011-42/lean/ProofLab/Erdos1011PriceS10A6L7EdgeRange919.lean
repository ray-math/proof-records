import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange919Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange919Table : List Erdos1011PriceWitness := [
  ⟨919, 1, 6, 4, 42⟩,
  ⟨919, 2, 6, 6, 42⟩,
  ⟨919, 4, 6, 4, 40⟩,
  ⟨919, 5, 4, 4, 68⟩,
  ⟨919, 16, 6, 2, 40⟩,
  ⟨919, 17, 4, 4, 66⟩,
  ⟨919, 18, 4, 6, 66⟩,
  ⟨919, 20, 4, 4, 68⟩,
  ⟨919, 21, 4, 6, 82⟩,
  ⟨919, 128, 6, 6, 42⟩,
  ⟨919, 129, 4, 6, 66⟩,
  ⟨919, 130, 4, 6, 66⟩,
  ⟨919, 132, 4, 6, 66⟩,
  ⟨919, 133, 4, 6, 82⟩,
  ⟨919, 144, 4, 6, 66⟩,
  ⟨919, 145, 4, 6, 80⟩,
  ⟨919, 146, 4, 6, 82⟩,
  ⟨919, 148, 4, 6, 82⟩,
  ⟨919, 149, 4, 6, 92⟩,
  ⟨919, 256, 6, 6, 42⟩,
  ⟨919, 257, 4, 6, 66⟩,
  ⟨919, 258, 4, 6, 66⟩,
  ⟨919, 260, 4, 6, 66⟩,
  ⟨919, 261, 4, 6, 82⟩,
  ⟨919, 272, 4, 6, 66⟩,
  ⟨919, 273, 4, 6, 80⟩,
  ⟨919, 274, 4, 6, 82⟩,
  ⟨919, 276, 4, 6, 82⟩,
  ⟨919, 277, 4, 6, 92⟩,
  ⟨919, 384, 4, 6, 66⟩,
  ⟨919, 385, 4, 8, 82⟩,
  ⟨919, 386, 4, 8, 82⟩,
  ⟨919, 388, 4, 8, 82⟩,
  ⟨919, 389, 4, 8, 92⟩,
  ⟨919, 400, 4, 6, 82⟩,
  ⟨919, 401, 4, 8, 90⟩,
  ⟨919, 402, 4, 8, 92⟩,
  ⟨919, 404, 4, 8, 92⟩,
  ⟨919, 405, 4, 8, 96⟩,
  ⟨919, 512, 6, 6, 42⟩,
  ⟨919, 513, 4, 6, 66⟩,
  ⟨919, 514, 4, 6, 66⟩,
  ⟨919, 516, 4, 6, 66⟩,
  ⟨919, 517, 4, 6, 82⟩,
  ⟨919, 528, 4, 6, 66⟩,
  ⟨919, 529, 4, 6, 80⟩,
  ⟨919, 530, 4, 6, 82⟩,
  ⟨919, 532, 4, 6, 82⟩,
  ⟨919, 533, 4, 6, 92⟩,
  ⟨919, 640, 4, 6, 66⟩,
  ⟨919, 641, 4, 8, 82⟩,
  ⟨919, 642, 4, 8, 82⟩,
  ⟨919, 644, 4, 8, 82⟩,
  ⟨919, 645, 4, 8, 92⟩,
  ⟨919, 656, 4, 6, 82⟩,
  ⟨919, 657, 4, 8, 90⟩,
  ⟨919, 658, 4, 8, 92⟩,
  ⟨919, 660, 4, 8, 92⟩,
  ⟨919, 661, 4, 8, 96⟩,
  ⟨919, 768, 4, 6, 66⟩,
  ⟨919, 769, 4, 8, 82⟩,
  ⟨919, 770, 4, 8, 82⟩,
  ⟨919, 772, 4, 8, 82⟩,
  ⟨919, 773, 4, 8, 92⟩,
  ⟨919, 784, 4, 6, 82⟩,
  ⟨919, 785, 4, 8, 90⟩,
  ⟨919, 786, 4, 8, 92⟩,
  ⟨919, 788, 4, 8, 92⟩,
  ⟨919, 789, 4, 8, 96⟩,
  ⟨919, 896, 3, 9, 82⟩,
  ⟨919, 897, 2, 10, 90⟩,
  ⟨919, 898, 2, 10, 86⟩,
  ⟨919, 900, 2, 10, 90⟩,
  ⟨919, 901, 2, 10, 92⟩,
  ⟨919, 912, 3, 9, 91⟩,
  ⟨919, 913, 2, 10, 90⟩,
  ⟨919, 914, 2, 10, 90⟩,
  ⟨919, 916, 2, 10, 94⟩,
  ⟨919, 917, 2, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange919Keys : erdos1011PriceS10A6L7EdgeRange919Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange919Domain 919 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange919Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange919Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange919 {R J : Nat}
    (hR : 919 ≤ R ∧ R < 920) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange919Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange919Keys erdos1011PriceS10A6L7EdgeRange919Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange919
