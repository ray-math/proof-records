import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range439Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range439Table : List Erdos1011PriceWitness := [
  ⟨439, 1, 4, 4, 34⟩,
  ⟨439, 2, 4, 4, 34⟩,
  ⟨439, 4, 4, 2, 34⟩,
  ⟨439, 5, 4, 4, 56⟩,
  ⟨439, 16, 4, 2, 34⟩,
  ⟨439, 17, 4, 4, 56⟩,
  ⟨439, 18, 3, 5, 55⟩,
  ⟨439, 20, 4, 4, 56⟩,
  ⟨439, 21, 3, 6, 70⟩,
  ⟨439, 32, 4, 2, 34⟩,
  ⟨439, 33, 4, 4, 56⟩,
  ⟨439, 34, 3, 5, 55⟩,
  ⟨439, 36, 4, 4, 54⟩,
  ⟨439, 37, 3, 6, 68⟩,
  ⟨439, 128, 4, 2, 34⟩,
  ⟨439, 129, 4, 4, 56⟩,
  ⟨439, 130, 3, 5, 55⟩,
  ⟨439, 132, 4, 4, 54⟩,
  ⟨439, 133, 3, 6, 68⟩,
  ⟨439, 144, 4, 4, 54⟩,
  ⟨439, 145, 3, 6, 68⟩,
  ⟨439, 146, 3, 6, 66⟩,
  ⟨439, 148, 4, 4, 70⟩,
  ⟨439, 149, 3, 6, 77⟩,
  ⟨439, 160, 4, 4, 56⟩,
  ⟨439, 161, 3, 6, 70⟩,
  ⟨439, 162, 3, 6, 68⟩,
  ⟨439, 164, 4, 4, 70⟩,
  ⟨439, 165, 3, 6, 77⟩,
  ⟨439, 256, 4, 4, 34⟩,
  ⟨439, 258, 3, 6, 53⟩,
  ⟨439, 260, 3, 5, 55⟩,
  ⟨439, 272, 3, 5, 55⟩,
  ⟨439, 274, 3, 6, 66⟩,
  ⟨439, 276, 3, 6, 68⟩,
  ⟨439, 288, 3, 5, 55⟩,
  ⟨439, 290, 3, 6, 66⟩,
  ⟨439, 292, 3, 6, 66⟩,
  ⟨440, 8, 6, 6, 32⟩,
  ⟨440, 16, 6, 6, 32⟩,
  ⟨440, 32, 6, 4, 32⟩,
  ⟨440, 40, 6, 6, 50⟩,
  ⟨440, 128, 6, 4, 32⟩,
  ⟨440, 136, 6, 6, 50⟩,
  ⟨440, 144, 4, 6, 50⟩,
  ⟨440, 160, 6, 6, 52⟩,
  ⟨440, 168, 6, 6, 62⟩,
  ⟨440, 256, 6, 6, 32⟩,
  ⟨440, 264, 6, 6, 52⟩,
  ⟨440, 272, 4, 8, 48⟩,
  ⟨440, 288, 6, 6, 50⟩,
  ⟨440, 296, 4, 6, 60⟩,
  ⟨441, 1, 4, 4, 36⟩,
  ⟨441, 8, 4, 4, 36⟩,
  ⟨441, 9, 4, 6, 52⟩,
  ⟨441, 16, 4, 6, 34⟩,
  ⟨441, 17, 4, 6, 52⟩,
  ⟨441, 32, 6, 4, 34⟩,
  ⟨441, 33, 4, 4, 54⟩,
  ⟨441, 40, 4, 4, 54⟩,
  ⟨441, 41, 4, 6, 62⟩,
  ⟨441, 128, 6, 4, 34⟩,
  ⟨441, 129, 4, 4, 54⟩,
  ⟨441, 136, 4, 4, 54⟩,
  ⟨441, 137, 4, 6, 62⟩,
  ⟨441, 144, 4, 6, 52⟩,
  ⟨441, 145, 4, 6, 64⟩,
  ⟨441, 160, 4, 4, 56⟩,
  ⟨441, 161, 4, 6, 66⟩,
  ⟨441, 168, 4, 6, 66⟩,
  ⟨441, 169, 4, 6, 70⟩,
  ⟨441, 256, 4, 6, 34⟩,
  ⟨441, 264, 4, 6, 52⟩,
  ⟨441, 272, 4, 6, 52⟩,
  ⟨441, 288, 4, 6, 52⟩,
  ⟨441, 296, 4, 6, 64⟩]

theorem erdos1011PriceS9A4L9Range439Keys : erdos1011PriceS9A4L9Range439Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range439Domain 439 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range439Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range439Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range439 {R J : Nat}
    (hR : 439 ≤ R ∧ R < 442) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range439Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range439Keys erdos1011PriceS9A4L9Range439Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range439
