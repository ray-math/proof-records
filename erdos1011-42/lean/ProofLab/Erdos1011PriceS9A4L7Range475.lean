import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range475Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range475Table : List Erdos1011PriceWitness := [
  ⟨475, 1, 4, 4, 34⟩,
  ⟨475, 2, 4, 2, 34⟩,
  ⟨475, 8, 4, 2, 34⟩,
  ⟨475, 9, 4, 4, 56⟩,
  ⟨475, 10, 4, 4, 56⟩,
  ⟨475, 16, 4, 2, 34⟩,
  ⟨475, 17, 4, 4, 56⟩,
  ⟨475, 18, 4, 4, 54⟩,
  ⟨475, 64, 4, 2, 34⟩,
  ⟨475, 66, 4, 4, 54⟩,
  ⟨475, 72, 4, 4, 54⟩,
  ⟨475, 74, 4, 4, 70⟩,
  ⟨475, 80, 4, 4, 56⟩,
  ⟨475, 82, 4, 4, 70⟩,
  ⟨475, 128, 4, 4, 34⟩,
  ⟨475, 129, 3, 6, 53⟩,
  ⟨475, 130, 4, 4, 56⟩,
  ⟨475, 136, 4, 4, 56⟩,
  ⟨475, 137, 3, 6, 66⟩,
  ⟨475, 138, 3, 6, 70⟩,
  ⟨475, 144, 4, 4, 56⟩,
  ⟨475, 145, 3, 6, 66⟩,
  ⟨475, 146, 3, 6, 68⟩,
  ⟨475, 192, 4, 4, 56⟩,
  ⟨475, 194, 3, 6, 68⟩,
  ⟨475, 200, 3, 6, 68⟩,
  ⟨475, 202, 3, 6, 77⟩,
  ⟨475, 208, 3, 6, 70⟩,
  ⟨475, 210, 3, 6, 77⟩,
  ⟨475, 256, 4, 4, 34⟩,
  ⟨475, 257, 3, 6, 53⟩,
  ⟨475, 258, 4, 4, 56⟩,
  ⟨475, 264, 4, 4, 56⟩,
  ⟨475, 265, 3, 6, 66⟩,
  ⟨475, 266, 3, 6, 70⟩,
  ⟨475, 272, 4, 4, 56⟩,
  ⟨475, 273, 3, 6, 66⟩,
  ⟨475, 274, 3, 6, 68⟩,
  ⟨475, 320, 4, 4, 56⟩,
  ⟨475, 322, 3, 6, 68⟩,
  ⟨475, 328, 3, 6, 68⟩,
  ⟨475, 330, 3, 6, 77⟩,
  ⟨475, 336, 3, 6, 70⟩,
  ⟨475, 338, 3, 6, 77⟩,
  ⟨475, 384, 3, 6, 53⟩,
  ⟨475, 385, 2, 8, 60⟩,
  ⟨475, 386, 2, 6, 66⟩,
  ⟨475, 392, 2, 6, 64⟩,
  ⟨475, 393, 2, 8, 64⟩,
  ⟨475, 394, 2, 8, 72⟩,
  ⟨475, 400, 2, 6, 64⟩,
  ⟨475, 401, 2, 8, 64⟩,
  ⟨475, 402, 2, 6, 70⟩,
  ⟨475, 448, 2, 6, 66⟩,
  ⟨475, 450, 2, 6, 72⟩,
  ⟨475, 456, 2, 6, 70⟩,
  ⟨475, 464, 2, 8, 72⟩]

theorem erdos1011PriceS9A4L7Range475Keys : erdos1011PriceS9A4L7Range475Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range475Domain 475 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range475Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range475Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range475 {R J : Nat}
    (hR : 475 ≤ R ∧ R < 476) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range475Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range475Keys erdos1011PriceS9A4L7Range475Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range475
