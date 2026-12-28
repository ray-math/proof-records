import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range310Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range310Table : List Erdos1011PriceWitness := [
  ⟨310, 2, 6, 6, 38⟩,
  ⟨310, 4, 6, 6, 38⟩,
  ⟨310, 16, 6, 6, 38⟩,
  ⟨310, 18, 6, 6, 58⟩,
  ⟨310, 20, 6, 6, 60⟩,
  ⟨310, 32, 6, 6, 38⟩,
  ⟨310, 34, 6, 8, 56⟩,
  ⟨310, 36, 6, 6, 58⟩,
  ⟨310, 256, 6, 8, 36⟩,
  ⟨310, 258, 6, 8, 54⟩,
  ⟨310, 260, 6, 8, 56⟩,
  ⟨310, 272, 6, 8, 56⟩,
  ⟨310, 274, 4, 8, 62⟩,
  ⟨310, 276, 6, 8, 64⟩,
  ⟨310, 288, 6, 8, 54⟩,
  ⟨310, 290, 4, 8, 56⟩,
  ⟨310, 292, 4, 8, 62⟩,
  ⟨311, 1, 6, 4, 40⟩,
  ⟨311, 2, 6, 6, 40⟩,
  ⟨311, 4, 6, 4, 40⟩,
  ⟨311, 5, 6, 6, 64⟩,
  ⟨311, 16, 6, 4, 40⟩,
  ⟨311, 17, 6, 6, 64⟩,
  ⟨311, 18, 4, 6, 64⟩,
  ⟨311, 20, 6, 6, 66⟩,
  ⟨311, 21, 4, 6, 80⟩,
  ⟨311, 32, 6, 4, 40⟩,
  ⟨311, 33, 6, 6, 66⟩,
  ⟨311, 34, 4, 6, 64⟩,
  ⟨311, 36, 6, 6, 64⟩,
  ⟨311, 37, 4, 6, 80⟩,
  ⟨311, 256, 6, 6, 40⟩,
  ⟨311, 257, 4, 6, 64⟩,
  ⟨311, 258, 4, 8, 56⟩,
  ⟨311, 260, 4, 6, 64⟩,
  ⟨311, 261, 4, 8, 74⟩,
  ⟨311, 272, 4, 6, 64⟩,
  ⟨311, 273, 4, 8, 74⟩,
  ⟨311, 274, 4, 8, 66⟩,
  ⟨311, 276, 4, 8, 74⟩,
  ⟨311, 277, 4, 8, 76⟩,
  ⟨311, 288, 4, 6, 64⟩,
  ⟨311, 289, 4, 8, 74⟩,
  ⟨311, 290, 4, 8, 66⟩,
  ⟨311, 292, 4, 8, 74⟩,
  ⟨311, 293, 4, 8, 76⟩,
  ⟨312, 8, 8, 6, 32⟩,
  ⟨312, 16, 8, 8, 32⟩,
  ⟨312, 32, 8, 6, 32⟩,
  ⟨312, 40, 8, 8, 48⟩,
  ⟨312, 256, 8, 8, 32⟩,
  ⟨312, 264, 6, 8, 48⟩,
  ⟨312, 272, 6, 8, 44⟩,
  ⟨312, 288, 6, 8, 48⟩,
  ⟨312, 296, 6, 8, 48⟩,
  ⟨313, 1, 8, 4, 38⟩,
  ⟨313, 8, 6, 6, 40⟩,
  ⟨313, 9, 6, 6, 58⟩,
  ⟨313, 16, 6, 8, 38⟩,
  ⟨313, 17, 6, 8, 58⟩,
  ⟨313, 32, 8, 6, 38⟩,
  ⟨313, 33, 6, 6, 60⟩,
  ⟨313, 40, 6, 6, 60⟩,
  ⟨313, 41, 6, 8, 68⟩,
  ⟨313, 256, 6, 8, 38⟩,
  ⟨313, 257, 6, 8, 58⟩,
  ⟨313, 264, 6, 8, 56⟩,
  ⟨313, 265, 6, 8, 64⟩,
  ⟨313, 272, 6, 8, 54⟩,
  ⟨313, 273, 4, 8, 62⟩,
  ⟨313, 288, 6, 8, 58⟩,
  ⟨313, 289, 6, 8, 66⟩,
  ⟨313, 296, 6, 8, 64⟩,
  ⟨313, 297, 6, 8, 60⟩]

theorem erdos1011PriceS9A4L7Range310Keys : erdos1011PriceS9A4L7Range310Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range310Domain 310 4 := by decide +kernel

theorem erdos1011PriceS9A4L7Range310Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range310Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range310 {R J : Nat}
    (hR : 310 ≤ R ∧ R < 314) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range310Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range310Keys erdos1011PriceS9A4L7Range310Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range310
