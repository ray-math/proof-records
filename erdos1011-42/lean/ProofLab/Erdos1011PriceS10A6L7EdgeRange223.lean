import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange223Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange223Table : List Erdos1011PriceWitness := [
  ⟨223, 1, 6, 6, 52⟩,
  ⟨223, 2, 6, 6, 52⟩,
  ⟨223, 4, 6, 6, 52⟩,
  ⟨223, 5, 6, 8, 84⟩,
  ⟨223, 8, 6, 6, 52⟩,
  ⟨223, 9, 6, 8, 84⟩,
  ⟨223, 10, 6, 8, 84⟩,
  ⟨223, 16, 6, 4, 52⟩,
  ⟨223, 17, 6, 6, 84⟩,
  ⟨223, 18, 6, 6, 84⟩,
  ⟨223, 20, 6, 6, 84⟩,
  ⟨223, 21, 6, 8, 106⟩,
  ⟨223, 64, 6, 4, 52⟩,
  ⟨223, 66, 6, 6, 84⟩,
  ⟨223, 68, 6, 6, 84⟩,
  ⟨223, 72, 6, 6, 84⟩,
  ⟨223, 74, 6, 8, 106⟩,
  ⟨223, 80, 6, 6, 84⟩,
  ⟨223, 82, 6, 8, 106⟩,
  ⟨223, 84, 6, 8, 106⟩,
  ⟨223, 128, 6, 6, 52⟩,
  ⟨223, 129, 6, 8, 84⟩,
  ⟨223, 130, 6, 8, 84⟩,
  ⟨223, 132, 6, 8, 84⟩,
  ⟨223, 133, 4, 10, 106⟩,
  ⟨223, 136, 6, 8, 84⟩,
  ⟨223, 137, 4, 10, 104⟩,
  ⟨223, 138, 4, 10, 106⟩,
  ⟨223, 144, 6, 6, 84⟩,
  ⟨223, 145, 6, 8, 106⟩,
  ⟨223, 146, 6, 8, 106⟩,
  ⟨223, 148, 6, 8, 106⟩,
  ⟨223, 149, 4, 10, 116⟩,
  ⟨223, 192, 6, 6, 84⟩,
  ⟨223, 194, 6, 8, 106⟩,
  ⟨223, 196, 6, 8, 106⟩,
  ⟨223, 200, 6, 8, 106⟩,
  ⟨223, 202, 4, 10, 116⟩,
  ⟨223, 208, 6, 8, 106⟩,
  ⟨223, 210, 5, 10, 120⟩,
  ⟨223, 212, 5, 10, 120⟩,
  ⟨224, 32, 10, 10, 32⟩,
  ⟨224, 64, 10, 10, 32⟩,
  ⟨224, 128, 10, 10, 32⟩,
  ⟨224, 160, 10, 12, 44⟩,
  ⟨224, 192, 10, 12, 44⟩,
  ⟨225, 1, 10, 8, 40⟩,
  ⟨225, 32, 10, 8, 40⟩,
  ⟨225, 33, 10, 10, 60⟩,
  ⟨225, 64, 10, 10, 40⟩,
  ⟨225, 128, 10, 10, 40⟩,
  ⟨225, 129, 8, 10, 62⟩,
  ⟨225, 160, 8, 10, 62⟩,
  ⟨225, 161, 8, 12, 66⟩,
  ⟨225, 192, 8, 12, 60⟩,
  ⟨226, 2, 10, 8, 40⟩,
  ⟨226, 32, 10, 10, 42⟩,
  ⟨226, 34, 10, 10, 62⟩,
  ⟨226, 64, 10, 8, 42⟩,
  ⟨226, 66, 10, 10, 62⟩,
  ⟨226, 128, 8, 10, 42⟩,
  ⟨226, 130, 8, 10, 60⟩,
  ⟨226, 160, 8, 12, 58⟩,
  ⟨226, 162, 8, 12, 62⟩,
  ⟨226, 192, 8, 10, 60⟩,
  ⟨226, 194, 8, 12, 64⟩]

theorem erdos1011PriceS10A6L7EdgeRange223Keys : erdos1011PriceS10A6L7EdgeRange223Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange223Domain 223 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange223Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange223Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange223 {R J : Nat}
    (hR : 223 ≤ R ∧ R < 227) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange223Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange223Keys erdos1011PriceS10A6L7EdgeRange223Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange223
