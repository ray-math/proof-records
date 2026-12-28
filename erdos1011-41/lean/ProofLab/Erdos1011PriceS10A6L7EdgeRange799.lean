import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange799Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange799Table : List Erdos1011PriceWitness := [
  ⟨799, 1, 6, 4, 42⟩,
  ⟨799, 2, 6, 6, 42⟩,
  ⟨799, 4, 6, 6, 42⟩,
  ⟨799, 5, 4, 6, 72⟩,
  ⟨799, 8, 6, 6, 42⟩,
  ⟨799, 9, 4, 6, 72⟩,
  ⟨799, 10, 4, 6, 72⟩,
  ⟨799, 16, 6, 4, 42⟩,
  ⟨799, 17, 4, 6, 72⟩,
  ⟨799, 18, 4, 6, 72⟩,
  ⟨799, 20, 4, 6, 72⟩,
  ⟨799, 21, 4, 6, 88⟩,
  ⟨799, 256, 6, 6, 42⟩,
  ⟨799, 257, 4, 6, 72⟩,
  ⟨799, 258, 4, 6, 72⟩,
  ⟨799, 260, 4, 6, 72⟩,
  ⟨799, 261, 4, 8, 88⟩,
  ⟨799, 264, 4, 6, 72⟩,
  ⟨799, 265, 4, 8, 88⟩,
  ⟨799, 266, 4, 8, 88⟩,
  ⟨799, 272, 4, 6, 72⟩,
  ⟨799, 273, 4, 6, 88⟩,
  ⟨799, 274, 4, 8, 88⟩,
  ⟨799, 276, 4, 8, 88⟩,
  ⟨799, 277, 4, 8, 98⟩,
  ⟨799, 512, 6, 6, 42⟩,
  ⟨799, 513, 4, 6, 72⟩,
  ⟨799, 514, 4, 6, 72⟩,
  ⟨799, 516, 4, 6, 72⟩,
  ⟨799, 517, 4, 8, 88⟩,
  ⟨799, 520, 4, 6, 72⟩,
  ⟨799, 521, 4, 8, 88⟩,
  ⟨799, 522, 4, 8, 88⟩,
  ⟨799, 528, 4, 6, 72⟩,
  ⟨799, 529, 4, 6, 88⟩,
  ⟨799, 530, 4, 8, 88⟩,
  ⟨799, 532, 4, 8, 88⟩,
  ⟨799, 533, 4, 8, 98⟩,
  ⟨799, 768, 4, 6, 72⟩,
  ⟨799, 769, 4, 8, 88⟩,
  ⟨799, 770, 4, 8, 88⟩,
  ⟨799, 772, 4, 8, 88⟩,
  ⟨799, 773, 4, 10, 100⟩,
  ⟨799, 776, 4, 8, 88⟩,
  ⟨799, 777, 4, 10, 100⟩,
  ⟨799, 778, 4, 10, 100⟩,
  ⟨799, 784, 4, 8, 88⟩,
  ⟨799, 785, 4, 8, 98⟩,
  ⟨799, 786, 4, 10, 100⟩,
  ⟨799, 788, 4, 10, 100⟩,
  ⟨799, 789, 4, 10, 104⟩,
  ⟨800, 32, 10, 8, 28⟩,
  ⟨800, 256, 10, 10, 30⟩,
  ⟨800, 288, 10, 10, 40⟩,
  ⟨800, 512, 10, 10, 30⟩,
  ⟨800, 544, 10, 10, 40⟩,
  ⟨800, 768, 8, 12, 40⟩,
  ⟨800, 800, 0, 12, 36⟩,
  ⟨801, 1, 10, 6, 38⟩,
  ⟨801, 32, 10, 6, 38⟩,
  ⟨801, 33, 10, 8, 56⟩,
  ⟨801, 256, 8, 10, 40⟩,
  ⟨801, 257, 8, 10, 58⟩,
  ⟨801, 288, 8, 10, 58⟩,
  ⟨801, 289, 8, 10, 60⟩,
  ⟨801, 512, 8, 10, 40⟩,
  ⟨801, 513, 8, 10, 58⟩,
  ⟨801, 544, 8, 10, 58⟩,
  ⟨801, 545, 8, 10, 60⟩,
  ⟨801, 768, 6, 12, 52⟩,
  ⟨801, 769, 6, 12, 56⟩,
  ⟨801, 800, 6, 12, 56⟩,
  ⟨801, 801, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange799Keys : erdos1011PriceS10A6L7EdgeRange799Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange799Domain 799 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange799Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange799Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange799 {R J : Nat}
    (hR : 799 ≤ R ∧ R < 802) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange799Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange799Keys erdos1011PriceS10A6L7EdgeRange799Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange799
