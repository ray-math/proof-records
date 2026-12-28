import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange298Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange298Table : List Erdos1011PriceWitness := [
  ⟨298, 2, 10, 8, 48⟩,
  ⟨298, 8, 10, 8, 48⟩,
  ⟨298, 10, 10, 10, 68⟩,
  ⟨298, 32, 10, 12, 46⟩,
  ⟨298, 34, 10, 12, 68⟩,
  ⟨298, 40, 10, 12, 68⟩,
  ⟨298, 42, 10, 12, 70⟩,
  ⟨298, 256, 10, 12, 46⟩,
  ⟨298, 258, 10, 12, 68⟩,
  ⟨298, 264, 10, 12, 68⟩,
  ⟨298, 266, 10, 12, 70⟩,
  ⟨298, 288, 8, 12, 60⟩,
  ⟨298, 290, 8, 12, 62⟩,
  ⟨298, 296, 8, 12, 62⟩,
  ⟨298, 298, 0, 12, 48⟩,
  ⟨299, 1, 10, 8, 54⟩,
  ⟨299, 2, 10, 8, 54⟩,
  ⟨299, 8, 10, 6, 52⟩,
  ⟨299, 9, 10, 8, 84⟩,
  ⟨299, 10, 10, 8, 84⟩,
  ⟨299, 32, 10, 10, 54⟩,
  ⟨299, 33, 10, 10, 86⟩,
  ⟨299, 34, 10, 10, 86⟩,
  ⟨299, 40, 10, 10, 84⟩,
  ⟨299, 41, 10, 10, 98⟩,
  ⟨299, 42, 10, 10, 98⟩,
  ⟨299, 256, 10, 10, 54⟩,
  ⟨299, 257, 10, 10, 86⟩,
  ⟨299, 258, 10, 10, 86⟩,
  ⟨299, 264, 10, 10, 84⟩,
  ⟨299, 265, 10, 10, 98⟩,
  ⟨299, 266, 10, 10, 98⟩,
  ⟨299, 288, 8, 12, 76⟩,
  ⟨299, 289, 6, 12, 86⟩,
  ⟨299, 290, 6, 12, 86⟩,
  ⟨299, 296, 8, 12, 88⟩,
  ⟨299, 297, 8, 12, 82⟩,
  ⟨299, 298, 8, 12, 82⟩,
  ⟨300, 4, 10, 10, 44⟩,
  ⟨300, 8, 10, 10, 44⟩,
  ⟨300, 32, 10, 10, 44⟩,
  ⟨300, 36, 10, 12, 66⟩,
  ⟨300, 40, 10, 12, 66⟩,
  ⟨300, 256, 10, 10, 44⟩,
  ⟨300, 260, 10, 12, 66⟩,
  ⟨300, 264, 10, 12, 66⟩,
  ⟨300, 288, 8, 12, 64⟩,
  ⟨300, 292, 8, 12, 64⟩,
  ⟨300, 296, 8, 12, 64⟩,
  ⟨301, 1, 10, 6, 52⟩,
  ⟨301, 4, 10, 8, 54⟩,
  ⟨301, 5, 10, 8, 84⟩,
  ⟨301, 8, 10, 8, 54⟩,
  ⟨301, 9, 10, 8, 84⟩,
  ⟨301, 32, 10, 10, 54⟩,
  ⟨301, 33, 10, 10, 84⟩,
  ⟨301, 36, 10, 10, 86⟩,
  ⟨301, 37, 10, 10, 98⟩,
  ⟨301, 40, 10, 10, 86⟩,
  ⟨301, 41, 10, 10, 98⟩,
  ⟨301, 256, 10, 10, 54⟩,
  ⟨301, 257, 10, 10, 84⟩,
  ⟨301, 260, 10, 10, 86⟩,
  ⟨301, 261, 10, 10, 98⟩,
  ⟨301, 264, 10, 10, 86⟩,
  ⟨301, 265, 10, 10, 98⟩,
  ⟨301, 288, 8, 12, 76⟩,
  ⟨301, 289, 8, 12, 88⟩,
  ⟨301, 292, 6, 12, 86⟩,
  ⟨301, 293, 8, 12, 82⟩,
  ⟨301, 296, 6, 12, 86⟩,
  ⟨301, 297, 8, 12, 82⟩]

theorem erdos1011PriceS10A6L5StarRange298Keys : erdos1011PriceS10A6L5StarRange298Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange298Domain 298 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange298Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange298Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange298 {R J : Nat}
    (hR : 298 ≤ R ∧ R < 302) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange298Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange298Keys erdos1011PriceS10A6L5StarRange298Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange298
