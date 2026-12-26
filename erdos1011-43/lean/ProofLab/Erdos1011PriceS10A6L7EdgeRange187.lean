import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange187Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange187Table : List Erdos1011PriceWitness := [
  ⟨187, 1, 8, 6, 52⟩,
  ⟨187, 2, 8, 6, 52⟩,
  ⟨187, 8, 8, 6, 52⟩,
  ⟨187, 9, 8, 8, 84⟩,
  ⟨187, 10, 8, 8, 86⟩,
  ⟨187, 16, 8, 8, 52⟩,
  ⟨187, 17, 6, 8, 86⟩,
  ⟨187, 18, 6, 8, 86⟩,
  ⟨187, 32, 8, 6, 52⟩,
  ⟨187, 33, 8, 8, 86⟩,
  ⟨187, 34, 8, 8, 84⟩,
  ⟨187, 40, 8, 8, 84⟩,
  ⟨187, 41, 8, 8, 104⟩,
  ⟨187, 42, 8, 8, 104⟩,
  ⟨187, 128, 8, 8, 52⟩,
  ⟨187, 129, 6, 8, 86⟩,
  ⟨187, 130, 6, 8, 86⟩,
  ⟨187, 136, 6, 8, 86⟩,
  ⟨187, 137, 6, 10, 100⟩,
  ⟨187, 138, 6, 10, 102⟩,
  ⟨187, 144, 6, 10, 78⟩,
  ⟨187, 145, 6, 10, 94⟩,
  ⟨187, 146, 6, 10, 94⟩,
  ⟨187, 160, 6, 8, 86⟩,
  ⟨187, 161, 6, 10, 102⟩,
  ⟨187, 162, 6, 10, 100⟩,
  ⟨187, 168, 6, 10, 100⟩,
  ⟨187, 169, 6, 10, 106⟩,
  ⟨187, 170, 6, 10, 106⟩,
  ⟨188, 4, 8, 8, 46⟩,
  ⟨188, 8, 8, 8, 46⟩,
  ⟨188, 16, 8, 8, 46⟩,
  ⟨188, 20, 8, 10, 72⟩,
  ⟨188, 32, 8, 8, 46⟩,
  ⟨188, 36, 8, 8, 72⟩,
  ⟨188, 40, 8, 10, 72⟩,
  ⟨188, 128, 8, 8, 46⟩,
  ⟨188, 132, 8, 10, 72⟩,
  ⟨188, 136, 8, 10, 72⟩,
  ⟨188, 144, 8, 10, 72⟩,
  ⟨188, 148, 8, 10, 86⟩,
  ⟨188, 160, 8, 10, 72⟩,
  ⟨188, 164, 8, 10, 84⟩,
  ⟨188, 168, 8, 10, 86⟩,
  ⟨189, 1, 8, 4, 52⟩,
  ⟨189, 4, 8, 6, 54⟩,
  ⟨189, 5, 8, 6, 86⟩,
  ⟨189, 8, 8, 8, 54⟩,
  ⟨189, 9, 8, 8, 86⟩,
  ⟨189, 16, 8, 8, 54⟩,
  ⟨189, 17, 8, 8, 86⟩,
  ⟨189, 20, 8, 8, 88⟩,
  ⟨189, 21, 8, 8, 106⟩,
  ⟨189, 32, 8, 6, 54⟩,
  ⟨189, 33, 8, 6, 86⟩,
  ⟨189, 36, 8, 8, 86⟩,
  ⟨189, 37, 8, 8, 104⟩,
  ⟨189, 40, 8, 8, 88⟩,
  ⟨189, 41, 8, 8, 106⟩,
  ⟨189, 128, 8, 8, 54⟩,
  ⟨189, 129, 8, 8, 86⟩,
  ⟨189, 132, 8, 8, 88⟩,
  ⟨189, 133, 8, 8, 106⟩,
  ⟨189, 136, 6, 10, 86⟩,
  ⟨189, 137, 6, 10, 102⟩,
  ⟨189, 144, 6, 10, 86⟩,
  ⟨189, 145, 6, 10, 102⟩,
  ⟨189, 148, 6, 10, 102⟩,
  ⟨189, 149, 6, 10, 108⟩,
  ⟨189, 160, 8, 8, 88⟩,
  ⟨189, 161, 8, 8, 106⟩,
  ⟨189, 164, 8, 10, 106⟩,
  ⟨189, 165, 8, 10, 110⟩,
  ⟨189, 168, 6, 10, 102⟩,
  ⟨189, 169, 6, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange187Keys : erdos1011PriceS10A6L7EdgeRange187Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange187Domain 187 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange187Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange187Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange187 {R J : Nat}
    (hR : 187 ≤ R ∧ R < 190) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange187Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange187Keys erdos1011PriceS10A6L7EdgeRange187Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange187
