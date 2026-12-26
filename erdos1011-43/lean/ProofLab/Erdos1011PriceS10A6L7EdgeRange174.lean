import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange174Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange174Table : List Erdos1011PriceWitness := [
  ⟨174, 2, 8, 8, 50⟩,
  ⟨174, 4, 8, 10, 48⟩,
  ⟨174, 8, 10, 8, 48⟩,
  ⟨174, 10, 8, 8, 76⟩,
  ⟨174, 32, 10, 6, 48⟩,
  ⟨174, 34, 8, 8, 74⟩,
  ⟨174, 36, 8, 10, 74⟩,
  ⟨174, 40, 8, 8, 76⟩,
  ⟨174, 42, 8, 10, 86⟩,
  ⟨174, 128, 8, 10, 48⟩,
  ⟨174, 130, 8, 10, 74⟩,
  ⟨174, 132, 8, 10, 74⟩,
  ⟨174, 136, 8, 10, 74⟩,
  ⟨174, 138, 8, 10, 86⟩,
  ⟨174, 160, 8, 10, 74⟩,
  ⟨174, 162, 8, 10, 84⟩,
  ⟨174, 164, 8, 10, 86⟩,
  ⟨174, 168, 8, 10, 86⟩,
  ⟨174, 170, 8, 10, 84⟩,
  ⟨175, 1, 8, 6, 54⟩,
  ⟨175, 2, 8, 8, 54⟩,
  ⟨175, 4, 8, 8, 54⟩,
  ⟨175, 5, 8, 8, 88⟩,
  ⟨175, 8, 8, 6, 54⟩,
  ⟨175, 9, 8, 8, 86⟩,
  ⟨175, 10, 8, 8, 88⟩,
  ⟨175, 32, 8, 4, 52⟩,
  ⟨175, 33, 8, 6, 86⟩,
  ⟨175, 34, 8, 8, 86⟩,
  ⟨175, 36, 8, 8, 86⟩,
  ⟨175, 37, 8, 8, 106⟩,
  ⟨175, 40, 8, 6, 86⟩,
  ⟨175, 41, 8, 8, 104⟩,
  ⟨175, 42, 8, 8, 106⟩,
  ⟨175, 128, 8, 8, 54⟩,
  ⟨175, 129, 8, 8, 88⟩,
  ⟨175, 130, 6, 10, 86⟩,
  ⟨175, 132, 6, 10, 86⟩,
  ⟨175, 133, 6, 10, 102⟩,
  ⟨175, 136, 8, 8, 88⟩,
  ⟨175, 137, 8, 10, 106⟩,
  ⟨175, 138, 6, 10, 102⟩,
  ⟨175, 160, 8, 8, 86⟩,
  ⟨175, 161, 8, 8, 106⟩,
  ⟨175, 162, 6, 10, 102⟩,
  ⟨175, 164, 6, 10, 102⟩,
  ⟨175, 165, 6, 10, 108⟩,
  ⟨175, 168, 8, 8, 106⟩,
  ⟨175, 169, 8, 10, 110⟩,
  ⟨175, 170, 6, 10, 108⟩,
  ⟨176, 16, 10, 10, 32⟩,
  ⟨176, 32, 10, 10, 32⟩,
  ⟨176, 128, 10, 10, 32⟩,
  ⟨176, 144, 10, 12, 44⟩,
  ⟨176, 160, 10, 12, 44⟩,
  ⟨177, 1, 10, 8, 40⟩,
  ⟨177, 16, 10, 10, 42⟩,
  ⟨177, 17, 10, 10, 62⟩,
  ⟨177, 32, 10, 8, 42⟩,
  ⟨177, 33, 10, 10, 62⟩,
  ⟨177, 128, 8, 10, 42⟩,
  ⟨177, 129, 8, 10, 60⟩,
  ⟨177, 144, 8, 12, 58⟩,
  ⟨177, 145, 8, 12, 62⟩,
  ⟨177, 160, 8, 10, 60⟩,
  ⟨177, 161, 8, 12, 64⟩,
  ⟨178, 2, 10, 8, 40⟩,
  ⟨178, 16, 10, 10, 40⟩,
  ⟨178, 18, 10, 10, 60⟩,
  ⟨178, 32, 10, 10, 40⟩,
  ⟨178, 34, 10, 10, 60⟩,
  ⟨178, 128, 10, 10, 40⟩,
  ⟨178, 130, 8, 10, 62⟩,
  ⟨178, 144, 8, 10, 62⟩,
  ⟨178, 146, 8, 12, 64⟩,
  ⟨178, 160, 8, 10, 62⟩,
  ⟨178, 162, 8, 12, 64⟩]

theorem erdos1011PriceS10A6L7EdgeRange174Keys : erdos1011PriceS10A6L7EdgeRange174Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange174Domain 174 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange174Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange174Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange174 {R J : Nat}
    (hR : 174 ≤ R ∧ R < 179) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange174Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange174Keys erdos1011PriceS10A6L7EdgeRange174Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange174
