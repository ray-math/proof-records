import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range307Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range307Table : List Erdos1011PriceWitness := [
  ⟨307, 1, 8, 8, 40⟩,
  ⟨307, 2, 8, 8, 40⟩,
  ⟨307, 16, 8, 8, 40⟩,
  ⟨307, 17, 6, 8, 68⟩,
  ⟨307, 18, 8, 8, 64⟩,
  ⟨307, 32, 8, 8, 40⟩,
  ⟨307, 33, 6, 8, 68⟩,
  ⟨307, 34, 8, 8, 66⟩,
  ⟨307, 256, 8, 8, 40⟩,
  ⟨307, 258, 8, 8, 66⟩,
  ⟨307, 272, 8, 8, 66⟩,
  ⟨307, 274, 6, 8, 78⟩,
  ⟨307, 288, 8, 8, 64⟩,
  ⟨307, 290, 6, 8, 78⟩,
  ⟨308, 4, 8, 8, 38⟩,
  ⟨308, 16, 8, 8, 38⟩,
  ⟨308, 20, 8, 8, 58⟩,
  ⟨308, 32, 8, 10, 36⟩,
  ⟨308, 36, 8, 10, 54⟩,
  ⟨308, 256, 8, 8, 38⟩,
  ⟨308, 260, 8, 8, 54⟩,
  ⟨308, 272, 8, 8, 56⟩,
  ⟨308, 276, 8, 10, 58⟩,
  ⟨308, 288, 8, 10, 52⟩,
  ⟨308, 292, 8, 10, 54⟩,
  ⟨309, 1, 8, 8, 44⟩,
  ⟨309, 4, 8, 6, 42⟩,
  ⟨309, 5, 8, 8, 68⟩,
  ⟨309, 16, 8, 8, 44⟩,
  ⟨309, 17, 8, 8, 68⟩,
  ⟨309, 20, 8, 8, 68⟩,
  ⟨309, 21, 8, 8, 80⟩,
  ⟨309, 32, 8, 8, 44⟩,
  ⟨309, 33, 8, 8, 70⟩,
  ⟨309, 36, 8, 8, 68⟩,
  ⟨309, 37, 8, 8, 80⟩,
  ⟨309, 256, 8, 8, 44⟩,
  ⟨309, 260, 8, 8, 68⟩,
  ⟨309, 272, 8, 8, 70⟩,
  ⟨309, 276, 8, 8, 80⟩,
  ⟨309, 288, 6, 10, 64⟩,
  ⟨309, 292, 6, 8, 74⟩,
  ⟨310, 2, 8, 8, 42⟩,
  ⟨310, 4, 8, 8, 42⟩,
  ⟨310, 16, 8, 8, 42⟩,
  ⟨310, 18, 8, 8, 66⟩,
  ⟨310, 20, 8, 8, 70⟩,
  ⟨310, 32, 8, 8, 42⟩,
  ⟨310, 34, 6, 8, 66⟩,
  ⟨310, 36, 6, 8, 66⟩,
  ⟨310, 256, 8, 6, 42⟩,
  ⟨310, 258, 8, 8, 68⟩,
  ⟨310, 260, 8, 8, 66⟩,
  ⟨310, 272, 8, 8, 66⟩,
  ⟨310, 274, 8, 8, 78⟩,
  ⟨310, 276, 8, 8, 80⟩,
  ⟨310, 288, 6, 8, 66⟩,
  ⟨310, 290, 6, 10, 74⟩,
  ⟨310, 292, 6, 8, 72⟩]

theorem erdos1011PriceS10A5L9Range307Keys : erdos1011PriceS10A5L9Range307Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range307Domain 307 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range307Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range307Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range307 {R J : Nat}
    (hR : 307 ≤ R ∧ R < 311) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range307Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range307Keys erdos1011PriceS10A5L9Range307Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range307
