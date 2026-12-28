import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range255Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range255Table : List Erdos1011PriceWitness := [
  ⟨255, 1, 3, 3, 32⟩,
  ⟨255, 2, 3, 3, 32⟩,
  ⟨255, 4, 3, 3, 32⟩,
  ⟨255, 5, 3, 5, 53⟩,
  ⟨255, 8, 3, 3, 32⟩,
  ⟨255, 9, 3, 5, 53⟩,
  ⟨255, 10, 3, 5, 53⟩,
  ⟨255, 16, 3, 3, 32⟩,
  ⟨255, 17, 3, 5, 53⟩,
  ⟨255, 18, 3, 5, 53⟩,
  ⟨255, 20, 3, 5, 53⟩,
  ⟨255, 21, 3, 6, 71⟩,
  ⟨255, 32, 3, 3, 32⟩,
  ⟨255, 33, 3, 5, 53⟩,
  ⟨255, 34, 3, 5, 53⟩,
  ⟨255, 36, 3, 5, 53⟩,
  ⟨255, 37, 3, 6, 71⟩,
  ⟨255, 40, 3, 5, 53⟩,
  ⟨255, 41, 3, 6, 71⟩,
  ⟨255, 42, 3, 6, 71⟩,
  ⟨255, 64, 3, 3, 32⟩,
  ⟨255, 66, 3, 5, 53⟩,
  ⟨255, 68, 3, 5, 53⟩,
  ⟨255, 72, 3, 5, 53⟩,
  ⟨255, 74, 3, 6, 71⟩,
  ⟨255, 80, 3, 5, 53⟩,
  ⟨255, 82, 3, 6, 71⟩,
  ⟨255, 84, 3, 6, 71⟩,
  ⟨255, 128, 3, 3, 32⟩,
  ⟨255, 129, 3, 5, 53⟩,
  ⟨255, 130, 3, 5, 53⟩,
  ⟨255, 132, 3, 5, 53⟩,
  ⟨255, 133, 3, 6, 72⟩,
  ⟨255, 136, 3, 5, 53⟩,
  ⟨255, 137, 3, 6, 71⟩,
  ⟨255, 138, 3, 6, 72⟩,
  ⟨255, 144, 3, 5, 53⟩,
  ⟨255, 145, 3, 6, 71⟩,
  ⟨255, 146, 3, 6, 71⟩,
  ⟨255, 148, 3, 6, 72⟩,
  ⟨255, 149, 3, 8, 86⟩,
  ⟨255, 160, 3, 5, 53⟩,
  ⟨255, 161, 3, 6, 72⟩,
  ⟨255, 162, 3, 6, 71⟩,
  ⟨255, 164, 3, 6, 71⟩,
  ⟨255, 165, 3, 8, 86⟩,
  ⟨255, 168, 3, 6, 72⟩,
  ⟨255, 169, 3, 8, 86⟩,
  ⟨255, 170, 3, 8, 86⟩,
  ⟨255, 192, 3, 5, 53⟩,
  ⟨255, 194, 3, 6, 72⟩,
  ⟨255, 196, 3, 6, 71⟩,
  ⟨255, 200, 3, 6, 71⟩,
  ⟨255, 202, 3, 8, 86⟩,
  ⟨255, 208, 3, 6, 72⟩,
  ⟨255, 210, 3, 8, 86⟩,
  ⟨255, 212, 3, 8, 86⟩,
  ⟨256, 256, 0, 10, 10⟩,
  ⟨257, 1, 10, 8, 18⟩,
  ⟨257, 256, 8, 10, 18⟩,
  ⟨257, 257, 0, 10, 20⟩,
  ⟨258, 2, 10, 8, 18⟩,
  ⟨258, 256, 8, 10, 18⟩,
  ⟨258, 258, 0, 10, 20⟩,
  ⟨259, 1, 8, 8, 26⟩,
  ⟨259, 2, 8, 8, 26⟩,
  ⟨259, 256, 8, 8, 26⟩,
  ⟨259, 257, 8, 10, 36⟩,
  ⟨259, 258, 8, 10, 36⟩,
  ⟨260, 4, 10, 8, 18⟩,
  ⟨260, 256, 8, 10, 18⟩,
  ⟨260, 260, 0, 10, 20⟩,
  ⟨261, 1, 10, 6, 28⟩,
  ⟨261, 4, 10, 6, 28⟩,
  ⟨261, 5, 10, 8, 36⟩,
  ⟨261, 256, 6, 10, 26⟩,
  ⟨261, 257, 6, 10, 34⟩,
  ⟨261, 260, 6, 10, 34⟩,
  ⟨261, 261, 0, 10, 30⟩]

theorem erdos1011PriceS9A5L7Range255Keys : erdos1011PriceS9A5L7Range255Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range255Domain 255 7 := by decide +kernel

theorem erdos1011PriceS9A5L7Range255Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range255Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range255 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 262) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range255Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range255Keys erdos1011PriceS9A5L7Range255Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range255
