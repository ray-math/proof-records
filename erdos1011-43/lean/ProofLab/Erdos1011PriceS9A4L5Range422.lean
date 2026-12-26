import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range422Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range422Table : List Erdos1011PriceWitness := [
  ⟨422, 2, 6, 6, 36⟩,
  ⟨422, 4, 6, 6, 36⟩,
  ⟨422, 32, 6, 6, 36⟩,
  ⟨422, 34, 6, 8, 56⟩,
  ⟨422, 36, 6, 8, 56⟩,
  ⟨422, 128, 6, 6, 36⟩,
  ⟨422, 130, 6, 8, 56⟩,
  ⟨422, 132, 6, 8, 56⟩,
  ⟨422, 160, 6, 8, 54⟩,
  ⟨422, 162, 6, 8, 62⟩,
  ⟨422, 164, 6, 8, 62⟩,
  ⟨422, 256, 6, 6, 36⟩,
  ⟨422, 258, 6, 8, 56⟩,
  ⟨422, 260, 6, 8, 56⟩,
  ⟨422, 288, 6, 8, 54⟩,
  ⟨422, 290, 6, 8, 62⟩,
  ⟨422, 292, 6, 8, 62⟩,
  ⟨422, 384, 6, 8, 54⟩,
  ⟨422, 386, 6, 8, 62⟩,
  ⟨422, 388, 6, 8, 62⟩,
  ⟨422, 416, 4, 8, 56⟩,
  ⟨422, 418, 4, 8, 52⟩,
  ⟨422, 420, 4, 8, 52⟩,
  ⟨423, 1, 6, 4, 36⟩,
  ⟨423, 2, 6, 6, 36⟩,
  ⟨423, 4, 6, 4, 36⟩,
  ⟨423, 5, 4, 6, 60⟩,
  ⟨423, 32, 6, 6, 36⟩,
  ⟨423, 33, 4, 6, 60⟩,
  ⟨423, 34, 4, 6, 60⟩,
  ⟨423, 36, 4, 6, 60⟩,
  ⟨423, 37, 4, 6, 72⟩,
  ⟨423, 128, 6, 6, 36⟩,
  ⟨423, 129, 4, 6, 60⟩,
  ⟨423, 130, 4, 6, 60⟩,
  ⟨423, 132, 4, 6, 60⟩,
  ⟨423, 133, 4, 6, 72⟩,
  ⟨423, 160, 4, 6, 60⟩,
  ⟨423, 161, 4, 8, 70⟩,
  ⟨423, 162, 4, 8, 68⟩,
  ⟨423, 164, 4, 8, 70⟩,
  ⟨423, 165, 4, 8, 72⟩,
  ⟨423, 256, 6, 6, 36⟩,
  ⟨423, 257, 4, 6, 60⟩,
  ⟨423, 258, 4, 6, 60⟩,
  ⟨423, 260, 4, 6, 60⟩,
  ⟨423, 261, 4, 6, 72⟩,
  ⟨423, 288, 4, 6, 60⟩,
  ⟨423, 289, 4, 8, 70⟩,
  ⟨423, 290, 4, 8, 68⟩,
  ⟨423, 292, 4, 8, 70⟩,
  ⟨423, 293, 4, 8, 72⟩,
  ⟨423, 384, 4, 6, 60⟩,
  ⟨423, 385, 4, 8, 70⟩,
  ⟨423, 386, 4, 8, 68⟩,
  ⟨423, 388, 4, 8, 70⟩,
  ⟨423, 389, 4, 8, 72⟩,
  ⟨423, 416, 4, 8, 68⟩,
  ⟨423, 417, 2, 8, 70⟩,
  ⟨423, 418, 2, 8, 66⟩,
  ⟨423, 420, 2, 8, 70⟩,
  ⟨424, 8, 8, 6, 30⟩,
  ⟨424, 32, 8, 8, 32⟩,
  ⟨424, 40, 8, 8, 48⟩,
  ⟨424, 128, 8, 8, 32⟩,
  ⟨424, 136, 8, 8, 48⟩,
  ⟨424, 160, 6, 8, 46⟩,
  ⟨424, 168, 6, 8, 48⟩,
  ⟨424, 256, 8, 8, 32⟩,
  ⟨424, 264, 8, 8, 48⟩,
  ⟨424, 288, 6, 8, 46⟩,
  ⟨424, 296, 6, 8, 48⟩,
  ⟨424, 384, 6, 8, 46⟩,
  ⟨424, 392, 6, 8, 48⟩,
  ⟨424, 416, 4, 8, 40⟩,
  ⟨424, 424, 0, 8, 32⟩]

theorem erdos1011PriceS9A4L5Range422Keys : erdos1011PriceS9A4L5Range422Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range422Domain 422 3 := by decide +kernel

theorem erdos1011PriceS9A4L5Range422Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range422Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range422 {R J : Nat}
    (hR : 422 ≤ R ∧ R < 425) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range422Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range422Keys erdos1011PriceS9A4L5Range422Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range422
