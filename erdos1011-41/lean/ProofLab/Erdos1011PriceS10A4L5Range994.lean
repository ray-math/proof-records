import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range994Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range994Table : List Erdos1011PriceWitness := [
  ⟨994, 2, 6, 4, 34⟩,
  ⟨994, 32, 6, 6, 36⟩,
  ⟨994, 34, 6, 6, 60⟩,
  ⟨994, 64, 6, 6, 36⟩,
  ⟨994, 66, 6, 6, 60⟩,
  ⟨994, 96, 6, 8, 64⟩,
  ⟨994, 98, 4, 8, 78⟩,
  ⟨994, 128, 6, 6, 36⟩,
  ⟨994, 130, 6, 6, 60⟩,
  ⟨994, 160, 6, 8, 64⟩,
  ⟨994, 162, 4, 8, 78⟩,
  ⟨994, 192, 6, 8, 64⟩,
  ⟨994, 194, 4, 8, 78⟩,
  ⟨994, 224, 4, 8, 72⟩,
  ⟨994, 226, 4, 8, 76⟩,
  ⟨994, 256, 6, 6, 36⟩,
  ⟨994, 258, 6, 6, 60⟩,
  ⟨994, 288, 6, 8, 64⟩,
  ⟨994, 290, 4, 8, 78⟩,
  ⟨994, 320, 6, 8, 64⟩,
  ⟨994, 322, 4, 8, 78⟩,
  ⟨994, 352, 4, 8, 72⟩,
  ⟨994, 354, 4, 8, 76⟩,
  ⟨994, 384, 6, 8, 64⟩,
  ⟨994, 386, 4, 8, 78⟩,
  ⟨994, 416, 4, 8, 72⟩,
  ⟨994, 418, 4, 8, 76⟩,
  ⟨994, 448, 4, 8, 72⟩,
  ⟨994, 450, 4, 8, 76⟩,
  ⟨994, 480, 4, 8, 70⟩,
  ⟨994, 512, 6, 6, 36⟩,
  ⟨994, 514, 6, 6, 60⟩,
  ⟨994, 544, 6, 8, 64⟩,
  ⟨994, 546, 4, 8, 78⟩,
  ⟨994, 576, 6, 8, 64⟩,
  ⟨994, 578, 4, 8, 78⟩,
  ⟨994, 608, 4, 8, 72⟩,
  ⟨994, 610, 4, 8, 76⟩,
  ⟨994, 640, 6, 8, 64⟩,
  ⟨994, 642, 4, 8, 78⟩,
  ⟨994, 672, 4, 8, 72⟩,
  ⟨994, 674, 4, 8, 76⟩,
  ⟨994, 704, 4, 8, 72⟩,
  ⟨994, 706, 4, 8, 76⟩,
  ⟨994, 736, 4, 8, 70⟩,
  ⟨994, 768, 6, 8, 64⟩,
  ⟨994, 770, 4, 8, 78⟩,
  ⟨994, 800, 4, 8, 72⟩,
  ⟨994, 802, 4, 8, 76⟩,
  ⟨994, 832, 4, 8, 72⟩,
  ⟨994, 834, 4, 8, 76⟩,
  ⟨994, 864, 4, 8, 70⟩,
  ⟨994, 896, 4, 8, 72⟩,
  ⟨994, 898, 4, 8, 76⟩,
  ⟨994, 928, 4, 8, 70⟩,
  ⟨994, 960, 4, 8, 70⟩]

theorem erdos1011PriceS10A4L5Range994Keys : erdos1011PriceS10A4L5Range994Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range994Domain 994 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range994Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range994Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range994 {R J : Nat}
    (hR : 994 ≤ R ∧ R < 995) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range994Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range994Keys erdos1011PriceS10A4L5Range994Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range994
