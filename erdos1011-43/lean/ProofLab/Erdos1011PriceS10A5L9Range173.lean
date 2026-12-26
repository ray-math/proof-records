import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range173Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range173Table : List Erdos1011PriceWitness := [
  ⟨173, 1, 8, 6, 44⟩,
  ⟨173, 4, 8, 8, 44⟩,
  ⟨173, 5, 8, 8, 70⟩,
  ⟨173, 8, 8, 8, 44⟩,
  ⟨173, 9, 8, 8, 68⟩,
  ⟨173, 32, 8, 6, 44⟩,
  ⟨173, 33, 8, 6, 68⟩,
  ⟨173, 36, 8, 8, 68⟩,
  ⟨173, 37, 6, 8, 78⟩,
  ⟨173, 40, 8, 8, 70⟩,
  ⟨173, 41, 6, 8, 78⟩,
  ⟨173, 128, 8, 6, 44⟩,
  ⟨173, 129, 8, 8, 68⟩,
  ⟨173, 132, 8, 8, 68⟩,
  ⟨173, 133, 6, 8, 80⟩,
  ⟨173, 136, 8, 8, 68⟩,
  ⟨173, 137, 6, 8, 76⟩,
  ⟨173, 160, 8, 8, 68⟩,
  ⟨173, 161, 8, 8, 76⟩,
  ⟨173, 164, 6, 8, 76⟩,
  ⟨173, 165, 8, 8, 74⟩,
  ⟨173, 168, 6, 8, 80⟩,
  ⟨173, 169, 8, 8, 74⟩,
  ⟨174, 2, 8, 8, 46⟩,
  ⟨174, 4, 8, 10, 44⟩,
  ⟨174, 8, 8, 8, 46⟩,
  ⟨174, 10, 8, 8, 72⟩,
  ⟨174, 32, 8, 6, 44⟩,
  ⟨174, 34, 8, 8, 70⟩,
  ⟨174, 36, 8, 8, 70⟩,
  ⟨174, 40, 8, 8, 70⟩,
  ⟨174, 42, 8, 8, 82⟩,
  ⟨174, 128, 8, 6, 46⟩,
  ⟨174, 130, 8, 8, 70⟩,
  ⟨174, 132, 8, 10, 70⟩,
  ⟨174, 136, 8, 8, 70⟩,
  ⟨174, 138, 8, 8, 80⟩,
  ⟨174, 160, 8, 6, 70⟩,
  ⟨174, 162, 8, 8, 78⟩,
  ⟨174, 164, 8, 10, 80⟩,
  ⟨174, 168, 8, 8, 80⟩,
  ⟨174, 170, 8, 10, 76⟩,
  ⟨175, 1, 8, 6, 52⟩,
  ⟨175, 2, 8, 8, 52⟩,
  ⟨175, 4, 8, 8, 52⟩,
  ⟨175, 5, 6, 8, 82⟩,
  ⟨175, 8, 8, 6, 52⟩,
  ⟨175, 9, 8, 8, 84⟩,
  ⟨175, 10, 6, 8, 82⟩,
  ⟨175, 32, 8, 4, 50⟩,
  ⟨175, 33, 8, 6, 82⟩,
  ⟨175, 34, 6, 8, 82⟩,
  ⟨175, 36, 6, 8, 82⟩,
  ⟨175, 37, 6, 8, 96⟩,
  ⟨175, 40, 8, 6, 84⟩,
  ⟨175, 41, 8, 8, 100⟩,
  ⟨175, 42, 6, 8, 98⟩,
  ⟨175, 128, 8, 4, 50⟩,
  ⟨175, 129, 8, 6, 84⟩,
  ⟨175, 130, 6, 8, 82⟩,
  ⟨175, 132, 6, 8, 82⟩,
  ⟨175, 133, 6, 8, 98⟩,
  ⟨175, 136, 8, 6, 82⟩,
  ⟨175, 137, 8, 8, 100⟩,
  ⟨175, 138, 6, 8, 96⟩,
  ⟨175, 160, 8, 6, 80⟩,
  ⟨175, 161, 8, 6, 100⟩,
  ⟨175, 162, 6, 8, 96⟩,
  ⟨175, 164, 6, 8, 96⟩,
  ⟨175, 165, 6, 8, 102⟩,
  ⟨175, 168, 8, 6, 100⟩,
  ⟨175, 169, 8, 8, 102⟩,
  ⟨175, 170, 6, 8, 102⟩,
  ⟨176, 16, 8, 10, 28⟩,
  ⟨176, 32, 10, 8, 30⟩,
  ⟨176, 128, 10, 8, 28⟩,
  ⟨176, 144, 8, 10, 38⟩,
  ⟨176, 160, 10, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range173Keys : erdos1011PriceS10A5L9Range173Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range173Domain 173 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range173Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range173Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range173 {R J : Nat}
    (hR : 173 ≤ R ∧ R < 177) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range173Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range173Keys erdos1011PriceS10A5L9Range173Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range173
