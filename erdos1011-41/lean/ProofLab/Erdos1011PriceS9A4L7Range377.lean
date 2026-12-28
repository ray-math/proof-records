import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range377Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range377Table : List Erdos1011PriceWitness := [
  ⟨377, 1, 6, 4, 36⟩,
  ⟨377, 8, 6, 4, 36⟩,
  ⟨377, 9, 4, 6, 60⟩,
  ⟨377, 16, 6, 6, 36⟩,
  ⟨377, 17, 4, 6, 60⟩,
  ⟨377, 32, 6, 6, 36⟩,
  ⟨377, 33, 4, 6, 60⟩,
  ⟨377, 40, 4, 6, 60⟩,
  ⟨377, 41, 4, 6, 72⟩,
  ⟨377, 64, 6, 6, 36⟩,
  ⟨377, 72, 4, 6, 60⟩,
  ⟨377, 80, 4, 6, 60⟩,
  ⟨377, 256, 6, 6, 36⟩,
  ⟨377, 257, 4, 6, 60⟩,
  ⟨377, 264, 4, 6, 60⟩,
  ⟨377, 265, 4, 6, 72⟩,
  ⟨377, 272, 4, 6, 60⟩,
  ⟨377, 273, 4, 8, 70⟩,
  ⟨377, 288, 4, 6, 60⟩,
  ⟨377, 289, 4, 8, 70⟩,
  ⟨377, 296, 4, 8, 70⟩,
  ⟨377, 297, 4, 8, 72⟩,
  ⟨377, 320, 4, 6, 60⟩,
  ⟨377, 328, 4, 8, 70⟩,
  ⟨377, 336, 4, 8, 68⟩,
  ⟨378, 2, 6, 2, 40⟩,
  ⟨378, 8, 6, 4, 42⟩,
  ⟨378, 10, 6, 4, 66⟩,
  ⟨378, 16, 6, 6, 42⟩,
  ⟨378, 18, 6, 6, 66⟩,
  ⟨378, 32, 6, 6, 42⟩,
  ⟨378, 34, 6, 6, 66⟩,
  ⟨378, 40, 6, 6, 68⟩,
  ⟨378, 42, 4, 6, 82⟩,
  ⟨378, 64, 6, 4, 42⟩,
  ⟨378, 66, 6, 4, 66⟩,
  ⟨378, 72, 6, 6, 66⟩,
  ⟨378, 74, 6, 6, 80⟩,
  ⟨378, 80, 6, 6, 68⟩,
  ⟨378, 82, 4, 6, 82⟩,
  ⟨378, 256, 6, 6, 42⟩,
  ⟨378, 258, 6, 6, 66⟩,
  ⟨378, 264, 6, 6, 68⟩,
  ⟨378, 266, 4, 6, 82⟩,
  ⟨378, 272, 4, 8, 62⟩,
  ⟨378, 274, 4, 8, 74⟩,
  ⟨378, 288, 4, 8, 62⟩,
  ⟨378, 290, 4, 8, 74⟩,
  ⟨378, 296, 4, 8, 72⟩,
  ⟨378, 298, 4, 8, 76⟩,
  ⟨378, 320, 6, 6, 68⟩,
  ⟨378, 322, 4, 6, 82⟩,
  ⟨378, 328, 4, 8, 80⟩,
  ⟨378, 330, 4, 8, 84⟩,
  ⟨378, 336, 4, 8, 72⟩,
  ⟨378, 338, 4, 8, 76⟩]

theorem erdos1011PriceS9A4L7Range377Keys : erdos1011PriceS9A4L7Range377Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range377Domain 377 2 := by decide +kernel

theorem erdos1011PriceS9A4L7Range377Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range377Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range377 {R J : Nat}
    (hR : 377 ≤ R ∧ R < 379) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range377Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range377Keys erdos1011PriceS9A4L7Range377Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range377
