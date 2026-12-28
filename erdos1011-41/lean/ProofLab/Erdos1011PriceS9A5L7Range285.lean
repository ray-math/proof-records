import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range285Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range285Table : List Erdos1011PriceWitness := [
  ⟨285, 1, 8, 4, 38⟩,
  ⟨285, 4, 8, 6, 38⟩,
  ⟨285, 5, 6, 6, 60⟩,
  ⟨285, 8, 6, 8, 38⟩,
  ⟨285, 9, 6, 8, 58⟩,
  ⟨285, 16, 6, 6, 40⟩,
  ⟨285, 17, 6, 6, 58⟩,
  ⟨285, 20, 6, 6, 60⟩,
  ⟨285, 21, 6, 8, 68⟩,
  ⟨285, 256, 6, 8, 38⟩,
  ⟨285, 257, 6, 8, 58⟩,
  ⟨285, 260, 6, 8, 58⟩,
  ⟨285, 261, 6, 8, 68⟩,
  ⟨285, 264, 6, 8, 58⟩,
  ⟨285, 265, 4, 8, 68⟩,
  ⟨285, 272, 6, 8, 58⟩,
  ⟨285, 273, 6, 8, 66⟩,
  ⟨285, 276, 6, 8, 68⟩,
  ⟨285, 277, 6, 8, 68⟩,
  ⟨286, 2, 6, 6, 36⟩,
  ⟨286, 4, 6, 6, 36⟩,
  ⟨286, 8, 6, 6, 36⟩,
  ⟨286, 10, 6, 8, 56⟩,
  ⟨286, 16, 6, 6, 36⟩,
  ⟨286, 18, 6, 6, 56⟩,
  ⟨286, 20, 6, 8, 56⟩,
  ⟨286, 256, 6, 6, 36⟩,
  ⟨286, 258, 6, 8, 56⟩,
  ⟨286, 260, 6, 8, 56⟩,
  ⟨286, 264, 6, 8, 56⟩,
  ⟨286, 266, 6, 8, 68⟩,
  ⟨286, 272, 6, 8, 56⟩,
  ⟨286, 274, 6, 8, 66⟩,
  ⟨286, 276, 6, 8, 68⟩,
  ⟨287, 1, 6, 4, 36⟩,
  ⟨287, 2, 6, 6, 36⟩,
  ⟨287, 4, 6, 6, 36⟩,
  ⟨287, 5, 4, 6, 60⟩,
  ⟨287, 8, 6, 6, 36⟩,
  ⟨287, 9, 4, 6, 60⟩,
  ⟨287, 10, 4, 6, 60⟩,
  ⟨287, 16, 6, 4, 36⟩,
  ⟨287, 17, 4, 6, 60⟩,
  ⟨287, 18, 4, 6, 60⟩,
  ⟨287, 20, 4, 6, 60⟩,
  ⟨287, 21, 4, 6, 72⟩,
  ⟨287, 256, 6, 6, 36⟩,
  ⟨287, 257, 4, 6, 60⟩,
  ⟨287, 258, 4, 6, 60⟩,
  ⟨287, 260, 4, 6, 60⟩,
  ⟨287, 261, 4, 8, 72⟩,
  ⟨287, 264, 4, 6, 60⟩,
  ⟨287, 265, 4, 8, 72⟩,
  ⟨287, 266, 4, 8, 72⟩,
  ⟨287, 272, 4, 6, 60⟩,
  ⟨287, 273, 4, 6, 72⟩,
  ⟨287, 274, 4, 8, 72⟩,
  ⟨287, 276, 4, 8, 72⟩,
  ⟨287, 277, 4, 8, 78⟩,
  ⟨288, 32, 10, 8, 18⟩,
  ⟨288, 256, 8, 10, 18⟩,
  ⟨288, 288, 0, 10, 20⟩,
  ⟨289, 1, 10, 6, 28⟩,
  ⟨289, 32, 10, 6, 28⟩,
  ⟨289, 33, 10, 8, 36⟩,
  ⟨289, 256, 6, 10, 26⟩,
  ⟨289, 257, 6, 10, 34⟩,
  ⟨289, 288, 6, 10, 34⟩,
  ⟨289, 289, 0, 10, 30⟩,
  ⟨290, 2, 8, 8, 28⟩,
  ⟨290, 32, 8, 8, 28⟩,
  ⟨290, 34, 8, 8, 36⟩,
  ⟨290, 256, 8, 10, 26⟩,
  ⟨290, 258, 6, 10, 36⟩,
  ⟨290, 288, 6, 10, 36⟩,
  ⟨290, 290, 0, 10, 30⟩]

theorem erdos1011PriceS9A5L7Range285Keys : erdos1011PriceS9A5L7Range285Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range285Domain 285 6 := by decide +kernel

theorem erdos1011PriceS9A5L7Range285Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range285Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range285 {R J : Nat}
    (hR : 285 ≤ R ∧ R < 291) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range285Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range285Keys erdos1011PriceS9A5L7Range285Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range285
