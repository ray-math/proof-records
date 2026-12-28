import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range444Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range444Table : List Erdos1011PriceWitness := [
  ⟨444, 4, 4, 4, 36⟩,
  ⟨444, 8, 4, 6, 34⟩,
  ⟨444, 16, 4, 6, 34⟩,
  ⟨444, 20, 4, 6, 52⟩,
  ⟨444, 32, 6, 4, 34⟩,
  ⟨444, 36, 4, 4, 54⟩,
  ⟨444, 40, 4, 6, 52⟩,
  ⟨444, 128, 6, 4, 34⟩,
  ⟨444, 132, 4, 4, 54⟩,
  ⟨444, 136, 4, 6, 52⟩,
  ⟨444, 144, 4, 6, 52⟩,
  ⟨444, 148, 4, 6, 64⟩,
  ⟨444, 160, 4, 4, 56⟩,
  ⟨444, 164, 4, 6, 66⟩,
  ⟨444, 168, 4, 6, 66⟩,
  ⟨444, 256, 4, 4, 36⟩,
  ⟨444, 260, 4, 6, 52⟩,
  ⟨444, 264, 4, 6, 52⟩,
  ⟨444, 272, 4, 6, 52⟩,
  ⟨444, 276, 3, 6, 64⟩,
  ⟨444, 288, 4, 4, 54⟩,
  ⟨444, 292, 4, 6, 62⟩,
  ⟨444, 296, 4, 6, 64⟩,
  ⟨445, 1, 4, 2, 34⟩,
  ⟨445, 4, 4, 2, 34⟩,
  ⟨445, 5, 4, 4, 56⟩,
  ⟨445, 8, 4, 4, 34⟩,
  ⟨445, 9, 4, 4, 56⟩,
  ⟨445, 16, 4, 4, 34⟩,
  ⟨445, 17, 4, 4, 56⟩,
  ⟨445, 20, 4, 4, 56⟩,
  ⟨445, 21, 3, 6, 70⟩,
  ⟨445, 32, 4, 2, 34⟩,
  ⟨445, 33, 4, 4, 54⟩,
  ⟨445, 36, 4, 4, 54⟩,
  ⟨445, 37, 4, 4, 70⟩,
  ⟨445, 40, 4, 4, 56⟩,
  ⟨445, 41, 3, 6, 68⟩,
  ⟨445, 128, 4, 2, 34⟩,
  ⟨445, 129, 4, 4, 54⟩,
  ⟨445, 132, 4, 4, 54⟩,
  ⟨445, 133, 4, 4, 70⟩,
  ⟨445, 136, 4, 4, 56⟩,
  ⟨445, 137, 3, 6, 68⟩,
  ⟨445, 144, 4, 4, 56⟩,
  ⟨445, 145, 3, 6, 68⟩,
  ⟨445, 148, 3, 6, 68⟩,
  ⟨445, 149, 3, 6, 77⟩,
  ⟨445, 160, 4, 4, 56⟩,
  ⟨445, 161, 4, 4, 70⟩,
  ⟨445, 164, 4, 4, 70⟩,
  ⟨445, 165, 4, 6, 80⟩,
  ⟨445, 168, 3, 6, 70⟩,
  ⟨445, 169, 3, 6, 77⟩,
  ⟨445, 256, 4, 4, 34⟩,
  ⟨445, 260, 3, 5, 55⟩,
  ⟨445, 264, 3, 6, 53⟩,
  ⟨445, 272, 3, 6, 53⟩,
  ⟨445, 276, 3, 6, 66⟩,
  ⟨445, 288, 3, 5, 55⟩,
  ⟨445, 292, 3, 6, 66⟩,
  ⟨445, 296, 3, 6, 66⟩]

theorem erdos1011PriceS9A4L9Range444Keys : erdos1011PriceS9A4L9Range444Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range444Domain 444 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range444Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range444Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range444 {R J : Nat}
    (hR : 444 ≤ R ∧ R < 446) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range444Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range444Keys erdos1011PriceS9A4L9Range444Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range444
