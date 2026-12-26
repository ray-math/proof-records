import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange799Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange799Table : List Erdos1011PriceWitness := [
  ⟨799, 1, 6, 6, 56⟩,
  ⟨799, 2, 6, 6, 56⟩,
  ⟨799, 4, 6, 6, 56⟩,
  ⟨799, 5, 6, 8, 88⟩,
  ⟨799, 8, 6, 6, 56⟩,
  ⟨799, 9, 6, 8, 88⟩,
  ⟨799, 10, 6, 8, 88⟩,
  ⟨799, 16, 6, 6, 56⟩,
  ⟨799, 18, 6, 8, 88⟩,
  ⟨799, 20, 6, 8, 88⟩,
  ⟨799, 256, 6, 6, 56⟩,
  ⟨799, 257, 6, 8, 88⟩,
  ⟨799, 258, 6, 8, 88⟩,
  ⟨799, 260, 6, 8, 88⟩,
  ⟨799, 261, 6, 10, 112⟩,
  ⟨799, 264, 6, 8, 88⟩,
  ⟨799, 265, 6, 10, 112⟩,
  ⟨799, 266, 6, 10, 112⟩,
  ⟨799, 272, 6, 8, 88⟩,
  ⟨799, 274, 6, 10, 112⟩,
  ⟨799, 276, 6, 10, 112⟩,
  ⟨799, 512, 6, 6, 56⟩,
  ⟨799, 513, 6, 8, 88⟩,
  ⟨799, 514, 6, 8, 88⟩,
  ⟨799, 516, 6, 8, 88⟩,
  ⟨799, 517, 6, 10, 112⟩,
  ⟨799, 520, 6, 8, 88⟩,
  ⟨799, 521, 6, 10, 112⟩,
  ⟨799, 522, 6, 10, 112⟩,
  ⟨799, 528, 6, 8, 88⟩,
  ⟨799, 530, 6, 10, 112⟩,
  ⟨799, 532, 6, 10, 112⟩,
  ⟨799, 768, 6, 8, 88⟩,
  ⟨799, 769, 6, 10, 112⟩,
  ⟨799, 770, 6, 10, 112⟩,
  ⟨799, 772, 6, 10, 112⟩,
  ⟨799, 773, 5, 12, 128⟩,
  ⟨799, 776, 6, 10, 112⟩,
  ⟨799, 777, 5, 12, 128⟩,
  ⟨799, 778, 5, 12, 128⟩,
  ⟨799, 784, 6, 10, 112⟩,
  ⟨799, 786, 5, 12, 128⟩,
  ⟨799, 788, 5, 12, 128⟩,
  ⟨800, 32, 10, 10, 30⟩,
  ⟨800, 256, 10, 10, 30⟩,
  ⟨800, 288, 10, 12, 44⟩,
  ⟨800, 512, 10, 10, 30⟩,
  ⟨800, 544, 10, 12, 44⟩,
  ⟨800, 768, 10, 12, 44⟩,
  ⟨800, 800, 0, 14, 42⟩,
  ⟨801, 1, 10, 8, 38⟩,
  ⟨801, 32, 10, 10, 40⟩,
  ⟨801, 33, 10, 10, 60⟩,
  ⟨801, 256, 10, 10, 40⟩,
  ⟨801, 257, 10, 10, 60⟩,
  ⟨801, 288, 8, 12, 62⟩,
  ⟨801, 289, 8, 12, 66⟩,
  ⟨801, 512, 10, 10, 40⟩,
  ⟨801, 513, 10, 10, 60⟩,
  ⟨801, 544, 8, 12, 62⟩,
  ⟨801, 545, 8, 12, 66⟩,
  ⟨801, 768, 8, 12, 62⟩,
  ⟨801, 769, 8, 12, 66⟩,
  ⟨801, 800, 6, 12, 64⟩,
  ⟨801, 801, 0, 14, 56⟩,
  ⟨802, 2, 10, 8, 38⟩,
  ⟨802, 32, 10, 10, 40⟩,
  ⟨802, 34, 10, 10, 60⟩,
  ⟨802, 256, 10, 10, 40⟩,
  ⟨802, 258, 10, 10, 60⟩,
  ⟨802, 288, 8, 12, 62⟩,
  ⟨802, 290, 8, 12, 66⟩,
  ⟨802, 512, 10, 10, 40⟩,
  ⟨802, 514, 10, 10, 60⟩,
  ⟨802, 544, 8, 12, 62⟩,
  ⟨802, 546, 8, 12, 66⟩,
  ⟨802, 768, 8, 12, 62⟩,
  ⟨802, 770, 8, 12, 66⟩,
  ⟨802, 800, 6, 12, 64⟩,
  ⟨802, 802, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange799Keys : erdos1011PriceS10A7L5EdgeRange799Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange799Domain 799 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange799Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange799Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange799 {R J : Nat}
    (hR : 799 ≤ R ∧ R < 803) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange799Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange799Keys erdos1011PriceS10A7L5EdgeRange799Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange799
