import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range310Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range310Table : List Erdos1011PriceWitness := [
  ⟨310, 2, 8, 8, 40⟩,
  ⟨310, 4, 8, 8, 40⟩,
  ⟨310, 16, 8, 6, 40⟩,
  ⟨310, 18, 8, 8, 64⟩,
  ⟨310, 20, 8, 8, 64⟩,
  ⟨310, 32, 8, 8, 40⟩,
  ⟨310, 34, 8, 8, 64⟩,
  ⟨310, 36, 8, 8, 64⟩,
  ⟨310, 48, 8, 8, 64⟩,
  ⟨310, 50, 8, 8, 72⟩,
  ⟨310, 52, 8, 8, 72⟩,
  ⟨310, 256, 8, 8, 40⟩,
  ⟨310, 258, 8, 8, 64⟩,
  ⟨310, 260, 8, 8, 64⟩,
  ⟨310, 272, 8, 8, 64⟩,
  ⟨310, 274, 8, 8, 72⟩,
  ⟨310, 276, 8, 8, 72⟩,
  ⟨310, 288, 8, 8, 64⟩,
  ⟨310, 290, 6, 8, 70⟩,
  ⟨310, 292, 6, 8, 70⟩,
  ⟨310, 304, 8, 8, 72⟩,
  ⟨310, 306, 6, 8, 64⟩,
  ⟨310, 308, 6, 8, 64⟩,
  ⟨311, 1, 8, 8, 48⟩,
  ⟨311, 2, 8, 8, 48⟩,
  ⟨311, 4, 8, 6, 48⟩,
  ⟨311, 5, 8, 8, 80⟩,
  ⟨311, 16, 8, 6, 48⟩,
  ⟨311, 18, 8, 8, 80⟩,
  ⟨311, 20, 8, 8, 80⟩,
  ⟨311, 32, 8, 8, 48⟩,
  ⟨311, 33, 8, 8, 80⟩,
  ⟨311, 34, 8, 8, 80⟩,
  ⟨311, 36, 8, 8, 80⟩,
  ⟨311, 37, 6, 8, 96⟩,
  ⟨311, 48, 8, 8, 80⟩,
  ⟨311, 50, 6, 8, 96⟩,
  ⟨311, 52, 8, 8, 96⟩,
  ⟨311, 256, 8, 8, 48⟩,
  ⟨311, 257, 8, 8, 80⟩,
  ⟨311, 258, 8, 8, 80⟩,
  ⟨311, 260, 8, 8, 80⟩,
  ⟨311, 261, 6, 8, 96⟩,
  ⟨311, 272, 8, 8, 80⟩,
  ⟨311, 274, 6, 8, 96⟩,
  ⟨311, 276, 8, 8, 96⟩,
  ⟨311, 288, 8, 8, 80⟩,
  ⟨311, 289, 6, 8, 90⟩,
  ⟨311, 290, 6, 8, 90⟩,
  ⟨311, 292, 6, 8, 96⟩,
  ⟨311, 293, 6, 8, 90⟩,
  ⟨311, 304, 6, 8, 96⟩,
  ⟨311, 306, 6, 8, 90⟩,
  ⟨311, 308, 6, 8, 96⟩,
  ⟨312, 8, 8, 8, 32⟩,
  ⟨312, 16, 8, 8, 32⟩,
  ⟨312, 32, 8, 8, 32⟩,
  ⟨312, 40, 8, 8, 48⟩,
  ⟨312, 48, 8, 8, 48⟩,
  ⟨312, 256, 8, 8, 32⟩,
  ⟨312, 264, 8, 8, 48⟩,
  ⟨312, 272, 8, 8, 48⟩,
  ⟨312, 288, 8, 8, 48⟩,
  ⟨312, 296, 8, 8, 48⟩,
  ⟨312, 304, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range310Keys : erdos1011PriceS10A4L5Range310Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range310Domain 310 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range310Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range310Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range310 {R J : Nat}
    (hR : 310 ≤ R ∧ R < 313) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range310Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range310Keys erdos1011PriceS10A4L5Range310Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range310
