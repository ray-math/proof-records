import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange310Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange310Table : List Erdos1011PriceWitness := [
  ⟨310, 2, 8, 8, 48⟩,
  ⟨310, 4, 8, 8, 48⟩,
  ⟨310, 16, 8, 8, 48⟩,
  ⟨310, 18, 8, 8, 74⟩,
  ⟨310, 20, 8, 8, 76⟩,
  ⟨310, 32, 8, 8, 48⟩,
  ⟨310, 34, 8, 10, 72⟩,
  ⟨310, 36, 8, 8, 74⟩,
  ⟨310, 256, 8, 10, 46⟩,
  ⟨310, 258, 8, 10, 72⟩,
  ⟨310, 260, 8, 10, 72⟩,
  ⟨310, 272, 8, 10, 72⟩,
  ⟨310, 274, 8, 10, 84⟩,
  ⟨310, 276, 8, 10, 86⟩,
  ⟨310, 288, 8, 10, 72⟩,
  ⟨310, 290, 6, 10, 80⟩,
  ⟨310, 292, 8, 10, 84⟩,
  ⟨311, 1, 8, 6, 52⟩,
  ⟨311, 2, 8, 8, 52⟩,
  ⟨311, 4, 8, 6, 52⟩,
  ⟨311, 5, 8, 8, 84⟩,
  ⟨311, 16, 8, 6, 52⟩,
  ⟨311, 17, 8, 8, 84⟩,
  ⟨311, 18, 6, 8, 86⟩,
  ⟨311, 20, 8, 8, 86⟩,
  ⟨311, 21, 8, 8, 104⟩,
  ⟨311, 32, 8, 6, 52⟩,
  ⟨311, 33, 8, 8, 86⟩,
  ⟨311, 34, 6, 8, 86⟩,
  ⟨311, 36, 8, 8, 84⟩,
  ⟨311, 37, 8, 8, 104⟩,
  ⟨311, 256, 8, 8, 52⟩,
  ⟨311, 257, 6, 8, 86⟩,
  ⟨311, 258, 6, 10, 78⟩,
  ⟨311, 260, 6, 8, 86⟩,
  ⟨311, 261, 6, 10, 100⟩,
  ⟨311, 272, 6, 8, 86⟩,
  ⟨311, 273, 6, 10, 100⟩,
  ⟨311, 274, 6, 10, 94⟩,
  ⟨311, 276, 6, 10, 102⟩,
  ⟨311, 277, 6, 10, 106⟩,
  ⟨311, 288, 6, 8, 86⟩,
  ⟨311, 289, 6, 10, 102⟩,
  ⟨311, 290, 6, 10, 94⟩,
  ⟨311, 292, 6, 10, 100⟩,
  ⟨311, 293, 6, 10, 106⟩,
  ⟨312, 8, 10, 8, 40⟩,
  ⟨312, 16, 10, 10, 40⟩,
  ⟨312, 32, 10, 8, 40⟩,
  ⟨312, 40, 10, 10, 60⟩,
  ⟨312, 256, 10, 10, 40⟩,
  ⟨312, 264, 8, 10, 62⟩,
  ⟨312, 272, 8, 12, 60⟩,
  ⟨312, 288, 8, 10, 62⟩,
  ⟨312, 296, 8, 12, 66⟩,
  ⟨313, 1, 10, 6, 48⟩,
  ⟨313, 8, 8, 8, 50⟩,
  ⟨313, 9, 8, 8, 74⟩,
  ⟨313, 16, 8, 10, 48⟩,
  ⟨313, 17, 8, 10, 74⟩,
  ⟨313, 32, 10, 8, 48⟩,
  ⟨313, 33, 8, 8, 76⟩,
  ⟨313, 40, 8, 8, 76⟩,
  ⟨313, 41, 8, 10, 86⟩,
  ⟨313, 256, 8, 10, 48⟩,
  ⟨313, 257, 8, 10, 74⟩,
  ⟨313, 264, 8, 10, 74⟩,
  ⟨313, 265, 8, 10, 84⟩,
  ⟨313, 272, 8, 10, 74⟩,
  ⟨313, 273, 8, 10, 86⟩,
  ⟨313, 288, 8, 10, 74⟩,
  ⟨313, 289, 8, 10, 86⟩,
  ⟨313, 296, 8, 10, 86⟩,
  ⟨313, 297, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange310Keys : erdos1011PriceS10A6L7EdgeRange310Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange310Domain 310 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange310Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange310Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange310 {R J : Nat}
    (hR : 310 ≤ R ∧ R < 314) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange310Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange310Keys erdos1011PriceS10A6L7EdgeRange310Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange310
