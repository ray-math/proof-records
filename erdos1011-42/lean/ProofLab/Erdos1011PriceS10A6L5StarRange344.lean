import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange344Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange344Table : List Erdos1011PriceWitness := [
  ⟨344, 8, 10, 10, 44⟩,
  ⟨344, 16, 10, 10, 44⟩,
  ⟨344, 64, 10, 10, 44⟩,
  ⟨344, 72, 10, 12, 66⟩,
  ⟨344, 80, 10, 12, 66⟩,
  ⟨344, 256, 10, 10, 44⟩,
  ⟨344, 264, 10, 12, 66⟩,
  ⟨344, 272, 10, 12, 66⟩,
  ⟨344, 320, 8, 12, 64⟩,
  ⟨344, 328, 8, 12, 64⟩,
  ⟨344, 336, 8, 12, 64⟩,
  ⟨345, 1, 10, 8, 50⟩,
  ⟨345, 8, 10, 8, 50⟩,
  ⟨345, 9, 8, 10, 80⟩,
  ⟨345, 16, 10, 10, 50⟩,
  ⟨345, 64, 10, 10, 50⟩,
  ⟨345, 65, 8, 10, 80⟩,
  ⟨345, 72, 8, 10, 80⟩,
  ⟨345, 73, 8, 10, 92⟩,
  ⟨345, 80, 8, 10, 80⟩,
  ⟨345, 256, 10, 10, 50⟩,
  ⟨345, 257, 8, 10, 80⟩,
  ⟨345, 264, 8, 10, 80⟩,
  ⟨345, 265, 8, 10, 92⟩,
  ⟨345, 272, 8, 10, 80⟩,
  ⟨345, 320, 8, 10, 80⟩,
  ⟨345, 321, 8, 12, 90⟩,
  ⟨345, 328, 8, 12, 90⟩,
  ⟨345, 329, 8, 12, 84⟩,
  ⟨345, 336, 8, 12, 88⟩,
  ⟨346, 2, 10, 6, 52⟩,
  ⟨346, 8, 10, 8, 54⟩,
  ⟨346, 10, 10, 8, 84⟩,
  ⟨346, 16, 10, 8, 54⟩,
  ⟨346, 18, 10, 8, 84⟩,
  ⟨346, 64, 10, 10, 54⟩,
  ⟨346, 66, 10, 10, 84⟩,
  ⟨346, 72, 10, 10, 86⟩,
  ⟨346, 74, 10, 10, 98⟩,
  ⟨346, 80, 10, 10, 86⟩,
  ⟨346, 82, 10, 10, 98⟩,
  ⟨346, 256, 10, 10, 54⟩,
  ⟨346, 258, 10, 10, 84⟩,
  ⟨346, 264, 10, 10, 86⟩,
  ⟨346, 266, 10, 10, 98⟩,
  ⟨346, 272, 10, 10, 86⟩,
  ⟨346, 274, 10, 10, 98⟩,
  ⟨346, 320, 8, 12, 76⟩,
  ⟨346, 322, 8, 12, 88⟩,
  ⟨346, 328, 6, 12, 86⟩,
  ⟨346, 330, 8, 12, 82⟩,
  ⟨346, 336, 6, 12, 86⟩,
  ⟨346, 338, 8, 12, 82⟩]

theorem erdos1011PriceS10A6L5StarRange344Keys : erdos1011PriceS10A6L5StarRange344Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange344Domain 344 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange344Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange344Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange344 {R J : Nat}
    (hR : 344 ≤ R ∧ R < 347) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange344Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange344Keys erdos1011PriceS10A6L5StarRange344Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange344
