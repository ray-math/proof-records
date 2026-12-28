import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range249Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range249Table : List Erdos1011PriceWitness := [
  ⟨249, 1, 6, 4, 36⟩,
  ⟨249, 8, 6, 4, 36⟩,
  ⟨249, 9, 4, 6, 60⟩,
  ⟨249, 16, 6, 6, 36⟩,
  ⟨249, 17, 4, 6, 60⟩,
  ⟨249, 32, 6, 6, 36⟩,
  ⟨249, 33, 4, 6, 60⟩,
  ⟨249, 40, 4, 6, 60⟩,
  ⟨249, 41, 4, 6, 72⟩,
  ⟨249, 64, 6, 6, 36⟩,
  ⟨249, 72, 4, 6, 60⟩,
  ⟨249, 80, 4, 6, 60⟩,
  ⟨249, 128, 6, 6, 36⟩,
  ⟨249, 129, 4, 6, 60⟩,
  ⟨249, 136, 4, 6, 60⟩,
  ⟨249, 137, 4, 6, 72⟩,
  ⟨249, 144, 4, 6, 60⟩,
  ⟨249, 145, 4, 8, 72⟩,
  ⟨249, 160, 4, 6, 60⟩,
  ⟨249, 161, 4, 8, 72⟩,
  ⟨249, 168, 4, 8, 72⟩,
  ⟨249, 169, 4, 8, 78⟩,
  ⟨249, 192, 4, 6, 60⟩,
  ⟨249, 200, 4, 8, 72⟩,
  ⟨249, 208, 4, 8, 72⟩,
  ⟨250, 2, 6, 2, 40⟩,
  ⟨250, 8, 6, 4, 42⟩,
  ⟨250, 10, 6, 4, 66⟩,
  ⟨250, 16, 6, 6, 42⟩,
  ⟨250, 18, 6, 6, 66⟩,
  ⟨250, 32, 6, 6, 42⟩,
  ⟨250, 34, 6, 6, 66⟩,
  ⟨250, 40, 6, 6, 68⟩,
  ⟨250, 42, 5, 6, 82⟩,
  ⟨250, 64, 6, 4, 42⟩,
  ⟨250, 66, 6, 4, 66⟩,
  ⟨250, 72, 6, 6, 66⟩,
  ⟨250, 74, 6, 6, 80⟩,
  ⟨250, 80, 6, 6, 68⟩,
  ⟨250, 82, 5, 6, 82⟩,
  ⟨250, 128, 6, 6, 42⟩,
  ⟨250, 130, 6, 6, 66⟩,
  ⟨250, 136, 6, 6, 68⟩,
  ⟨250, 138, 4, 6, 82⟩,
  ⟨250, 144, 4, 8, 64⟩,
  ⟨250, 146, 4, 8, 76⟩,
  ⟨250, 160, 4, 8, 64⟩,
  ⟨250, 162, 4, 8, 76⟩,
  ⟨250, 168, 4, 8, 76⟩,
  ⟨250, 170, 4, 8, 82⟩,
  ⟨250, 192, 6, 6, 68⟩,
  ⟨250, 194, 4, 6, 82⟩,
  ⟨250, 200, 4, 8, 80⟩,
  ⟨250, 202, 4, 8, 86⟩,
  ⟨250, 208, 4, 8, 76⟩,
  ⟨250, 210, 4, 8, 82⟩]

theorem erdos1011PriceS9A5L7Range249Keys : erdos1011PriceS9A5L7Range249Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range249Domain 249 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range249Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range249Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range249 {R J : Nat}
    (hR : 249 ≤ R ∧ R < 251) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range249Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range249Keys erdos1011PriceS9A5L7Range249Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range249
