import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range446Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range446Table : List Erdos1011PriceWitness := [
  ⟨446, 2, 4, 2, 34⟩,
  ⟨446, 4, 4, 4, 34⟩,
  ⟨446, 8, 4, 4, 34⟩,
  ⟨446, 10, 4, 4, 56⟩,
  ⟨446, 16, 4, 4, 34⟩,
  ⟨446, 18, 3, 5, 55⟩,
  ⟨446, 20, 3, 6, 53⟩,
  ⟨446, 32, 4, 2, 34⟩,
  ⟨446, 34, 4, 4, 54⟩,
  ⟨446, 36, 3, 5, 55⟩,
  ⟨446, 40, 4, 4, 56⟩,
  ⟨446, 42, 3, 6, 68⟩,
  ⟨446, 128, 4, 2, 34⟩,
  ⟨446, 130, 4, 4, 54⟩,
  ⟨446, 132, 3, 5, 55⟩,
  ⟨446, 136, 4, 4, 56⟩,
  ⟨446, 138, 3, 6, 68⟩,
  ⟨446, 144, 3, 5, 55⟩,
  ⟨446, 146, 3, 6, 66⟩,
  ⟨446, 148, 3, 6, 66⟩,
  ⟨446, 160, 4, 4, 56⟩,
  ⟨446, 162, 4, 4, 70⟩,
  ⟨446, 164, 3, 6, 68⟩,
  ⟨446, 168, 3, 6, 70⟩,
  ⟨446, 170, 3, 6, 77⟩,
  ⟨446, 256, 4, 2, 34⟩,
  ⟨446, 258, 4, 4, 56⟩,
  ⟨446, 260, 3, 5, 55⟩,
  ⟨446, 264, 4, 4, 56⟩,
  ⟨446, 266, 3, 6, 70⟩,
  ⟨446, 272, 3, 5, 55⟩,
  ⟨446, 274, 3, 6, 68⟩,
  ⟨446, 276, 3, 6, 66⟩,
  ⟨446, 288, 4, 4, 54⟩,
  ⟨446, 290, 4, 4, 70⟩,
  ⟨446, 292, 3, 6, 66⟩,
  ⟨446, 296, 3, 6, 68⟩,
  ⟨446, 298, 3, 6, 77⟩]

theorem erdos1011PriceS9A4L9Range446Keys : erdos1011PriceS9A4L9Range446Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range446Domain 446 1 := by decide +kernel

theorem erdos1011PriceS9A4L9Range446Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range446Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range446 {R J : Nat}
    (hR : 446 ≤ R ∧ R < 447) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range446Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range446Keys erdos1011PriceS9A4L9Range446Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range446
