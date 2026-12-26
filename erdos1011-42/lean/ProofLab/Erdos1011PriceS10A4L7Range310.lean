import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range310Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range310Table : List Erdos1011PriceWitness := [
  ⟨310, 2, 8, 8, 40⟩,
  ⟨310, 4, 8, 8, 40⟩,
  ⟨310, 16, 8, 8, 40⟩,
  ⟨310, 18, 8, 8, 64⟩,
  ⟨310, 20, 8, 8, 64⟩,
  ⟨310, 32, 8, 8, 40⟩,
  ⟨310, 34, 8, 8, 64⟩,
  ⟨310, 36, 8, 8, 64⟩,
  ⟨310, 256, 8, 8, 40⟩,
  ⟨310, 258, 8, 8, 64⟩,
  ⟨310, 260, 8, 8, 64⟩,
  ⟨310, 272, 8, 8, 64⟩,
  ⟨310, 274, 6, 8, 72⟩,
  ⟨310, 276, 8, 8, 72⟩,
  ⟨310, 288, 8, 8, 64⟩,
  ⟨310, 290, 6, 8, 68⟩,
  ⟨310, 292, 6, 8, 72⟩,
  ⟨311, 1, 8, 6, 48⟩,
  ⟨311, 2, 8, 8, 48⟩,
  ⟨311, 4, 8, 6, 48⟩,
  ⟨311, 5, 8, 8, 80⟩,
  ⟨311, 16, 8, 6, 48⟩,
  ⟨311, 17, 8, 8, 80⟩,
  ⟨311, 18, 6, 8, 78⟩,
  ⟨311, 20, 8, 8, 80⟩,
  ⟨311, 21, 6, 8, 96⟩,
  ⟨311, 32, 8, 6, 48⟩,
  ⟨311, 33, 8, 8, 80⟩,
  ⟨311, 34, 6, 8, 78⟩,
  ⟨311, 36, 8, 8, 80⟩,
  ⟨311, 37, 6, 8, 96⟩,
  ⟨311, 256, 8, 8, 48⟩,
  ⟨311, 257, 6, 8, 78⟩,
  ⟨311, 258, 6, 8, 72⟩,
  ⟨311, 260, 6, 8, 78⟩,
  ⟨311, 261, 6, 8, 90⟩,
  ⟨311, 272, 6, 8, 78⟩,
  ⟨311, 273, 6, 8, 90⟩,
  ⟨311, 274, 6, 8, 84⟩,
  ⟨311, 276, 6, 8, 90⟩,
  ⟨311, 277, 6, 8, 90⟩,
  ⟨311, 288, 6, 8, 78⟩,
  ⟨311, 289, 6, 8, 90⟩,
  ⟨311, 290, 6, 8, 84⟩,
  ⟨311, 292, 6, 8, 90⟩,
  ⟨311, 293, 6, 8, 90⟩,
  ⟨312, 8, 8, 8, 32⟩,
  ⟨312, 16, 8, 8, 32⟩,
  ⟨312, 32, 8, 8, 32⟩,
  ⟨312, 40, 8, 8, 48⟩,
  ⟨312, 256, 8, 8, 32⟩,
  ⟨312, 264, 8, 8, 48⟩,
  ⟨312, 272, 8, 8, 48⟩,
  ⟨312, 288, 8, 8, 48⟩,
  ⟨312, 296, 8, 8, 48⟩,
  ⟨313, 1, 8, 6, 40⟩,
  ⟨313, 8, 8, 8, 40⟩,
  ⟨313, 9, 8, 8, 64⟩,
  ⟨313, 16, 8, 8, 40⟩,
  ⟨313, 17, 8, 8, 64⟩,
  ⟨313, 32, 8, 8, 40⟩,
  ⟨313, 33, 8, 8, 64⟩,
  ⟨313, 40, 8, 8, 64⟩,
  ⟨313, 41, 8, 8, 72⟩,
  ⟨313, 256, 8, 8, 40⟩,
  ⟨313, 257, 8, 8, 64⟩,
  ⟨313, 264, 8, 8, 64⟩,
  ⟨313, 265, 8, 8, 72⟩,
  ⟨313, 272, 8, 8, 64⟩,
  ⟨313, 273, 6, 8, 72⟩,
  ⟨313, 288, 8, 8, 64⟩,
  ⟨313, 289, 8, 8, 72⟩,
  ⟨313, 296, 8, 8, 72⟩,
  ⟨313, 297, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range310Keys : erdos1011PriceS10A4L7Range310Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range310Domain 310 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range310Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range310Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range310 {R J : Nat}
    (hR : 310 ≤ R ∧ R < 314) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range310Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range310Keys erdos1011PriceS10A4L7Range310Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range310
