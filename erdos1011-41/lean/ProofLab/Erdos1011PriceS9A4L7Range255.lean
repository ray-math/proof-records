import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range255Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range255Table : List Erdos1011PriceWitness := [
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
  ⟨255, 21, 3, 6, 70⟩,
  ⟨255, 32, 3, 3, 32⟩,
  ⟨255, 33, 3, 5, 53⟩,
  ⟨255, 34, 3, 5, 53⟩,
  ⟨255, 36, 3, 5, 53⟩,
  ⟨255, 37, 3, 6, 70⟩,
  ⟨255, 40, 3, 5, 53⟩,
  ⟨255, 41, 3, 6, 70⟩,
  ⟨255, 42, 3, 6, 70⟩,
  ⟨255, 64, 3, 3, 32⟩,
  ⟨255, 66, 3, 5, 53⟩,
  ⟨255, 68, 3, 5, 53⟩,
  ⟨255, 72, 3, 5, 53⟩,
  ⟨255, 74, 3, 6, 70⟩,
  ⟨255, 80, 3, 5, 53⟩,
  ⟨255, 82, 3, 6, 70⟩,
  ⟨255, 84, 3, 6, 70⟩,
  ⟨255, 128, 3, 3, 32⟩,
  ⟨255, 129, 3, 5, 53⟩,
  ⟨255, 130, 3, 5, 53⟩,
  ⟨255, 132, 3, 5, 53⟩,
  ⟨255, 133, 3, 6, 70⟩,
  ⟨255, 136, 3, 5, 53⟩,
  ⟨255, 137, 3, 6, 70⟩,
  ⟨255, 138, 3, 6, 70⟩,
  ⟨255, 144, 3, 5, 53⟩,
  ⟨255, 145, 3, 6, 70⟩,
  ⟨255, 146, 3, 6, 70⟩,
  ⟨255, 148, 3, 6, 70⟩,
  ⟨255, 149, 3, 8, 84⟩,
  ⟨255, 160, 3, 5, 53⟩,
  ⟨255, 161, 3, 6, 70⟩,
  ⟨255, 162, 3, 6, 70⟩,
  ⟨255, 164, 3, 6, 70⟩,
  ⟨255, 165, 3, 8, 84⟩,
  ⟨255, 168, 3, 6, 70⟩,
  ⟨255, 169, 3, 8, 84⟩,
  ⟨255, 170, 3, 8, 84⟩,
  ⟨255, 192, 3, 5, 53⟩,
  ⟨255, 194, 3, 6, 70⟩,
  ⟨255, 196, 3, 6, 70⟩,
  ⟨255, 200, 3, 6, 70⟩,
  ⟨255, 202, 3, 8, 84⟩,
  ⟨255, 208, 3, 6, 70⟩,
  ⟨255, 210, 3, 8, 84⟩,
  ⟨255, 212, 3, 8, 84⟩,
  ⟨256, 256, 0, 8, 8⟩,
  ⟨257, 1, 8, 8, 16⟩,
  ⟨257, 256, 8, 8, 16⟩,
  ⟨257, 257, 0, 8, 16⟩,
  ⟨258, 2, 8, 8, 16⟩,
  ⟨258, 256, 8, 8, 16⟩,
  ⟨258, 258, 0, 8, 16⟩,
  ⟨259, 1, 8, 8, 24⟩,
  ⟨259, 2, 8, 8, 24⟩,
  ⟨259, 256, 8, 8, 24⟩,
  ⟨259, 257, 8, 8, 32⟩,
  ⟨259, 258, 8, 8, 32⟩,
  ⟨260, 4, 8, 8, 16⟩,
  ⟨260, 256, 8, 8, 16⟩,
  ⟨260, 260, 0, 8, 16⟩,
  ⟨261, 1, 8, 6, 24⟩,
  ⟨261, 4, 8, 6, 24⟩,
  ⟨261, 5, 8, 8, 32⟩,
  ⟨261, 256, 6, 8, 24⟩,
  ⟨261, 257, 6, 8, 30⟩,
  ⟨261, 260, 6, 8, 30⟩,
  ⟨261, 261, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L7Range255Keys : erdos1011PriceS9A4L7Range255Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range255Domain 255 7 := by decide +kernel

theorem erdos1011PriceS9A4L7Range255Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range255Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range255 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 262) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range255Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range255Keys erdos1011PriceS9A4L7Range255Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range255
