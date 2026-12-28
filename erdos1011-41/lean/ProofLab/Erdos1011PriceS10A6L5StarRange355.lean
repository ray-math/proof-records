import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange355Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange355Table : List Erdos1011PriceWitness := [
  ⟨355, 1, 8, 8, 46⟩,
  ⟨355, 2, 8, 8, 46⟩,
  ⟨355, 32, 8, 8, 46⟩,
  ⟨355, 33, 8, 10, 72⟩,
  ⟨355, 34, 8, 10, 72⟩,
  ⟨355, 64, 8, 8, 46⟩,
  ⟨355, 65, 8, 10, 72⟩,
  ⟨355, 66, 8, 10, 72⟩,
  ⟨355, 96, 8, 10, 72⟩,
  ⟨355, 97, 8, 10, 86⟩,
  ⟨355, 98, 8, 10, 86⟩,
  ⟨355, 256, 8, 8, 46⟩,
  ⟨355, 257, 8, 10, 72⟩,
  ⟨355, 258, 8, 10, 72⟩,
  ⟨355, 288, 8, 10, 72⟩,
  ⟨355, 289, 8, 10, 86⟩,
  ⟨355, 290, 8, 10, 86⟩,
  ⟨355, 320, 8, 10, 72⟩,
  ⟨355, 321, 8, 10, 86⟩,
  ⟨355, 322, 8, 10, 86⟩,
  ⟨355, 352, 6, 12, 80⟩,
  ⟨355, 353, 6, 12, 76⟩,
  ⟨355, 354, 6, 12, 76⟩,
  ⟨356, 4, 10, 8, 38⟩,
  ⟨356, 32, 10, 10, 40⟩,
  ⟨356, 36, 10, 10, 60⟩,
  ⟨356, 64, 10, 10, 40⟩,
  ⟨356, 68, 10, 10, 60⟩,
  ⟨356, 96, 8, 12, 62⟩,
  ⟨356, 100, 8, 12, 66⟩,
  ⟨356, 256, 10, 10, 40⟩,
  ⟨356, 260, 10, 10, 60⟩,
  ⟨356, 288, 8, 12, 62⟩,
  ⟨356, 292, 8, 12, 66⟩,
  ⟨356, 320, 8, 12, 62⟩,
  ⟨356, 324, 8, 12, 66⟩,
  ⟨356, 352, 6, 12, 58⟩,
  ⟨356, 356, 0, 12, 48⟩,
  ⟨357, 1, 10, 6, 48⟩,
  ⟨357, 4, 10, 6, 48⟩,
  ⟨357, 5, 8, 8, 76⟩,
  ⟨357, 32, 8, 10, 50⟩,
  ⟨357, 33, 8, 10, 76⟩,
  ⟨357, 36, 8, 10, 76⟩,
  ⟨357, 37, 8, 10, 86⟩,
  ⟨357, 64, 8, 10, 50⟩,
  ⟨357, 65, 8, 10, 76⟩,
  ⟨357, 68, 8, 10, 76⟩,
  ⟨357, 69, 8, 10, 86⟩,
  ⟨357, 96, 8, 10, 76⟩,
  ⟨357, 97, 8, 10, 88⟩,
  ⟨357, 100, 8, 10, 88⟩,
  ⟨357, 101, 8, 12, 84⟩,
  ⟨357, 256, 8, 10, 50⟩,
  ⟨357, 257, 8, 10, 76⟩,
  ⟨357, 260, 8, 10, 76⟩,
  ⟨357, 261, 8, 10, 86⟩,
  ⟨357, 288, 8, 10, 76⟩,
  ⟨357, 289, 8, 10, 88⟩,
  ⟨357, 292, 8, 10, 88⟩,
  ⟨357, 293, 8, 12, 84⟩,
  ⟨357, 320, 8, 10, 76⟩,
  ⟨357, 321, 8, 10, 88⟩,
  ⟨357, 324, 8, 10, 88⟩,
  ⟨357, 325, 8, 12, 84⟩,
  ⟨357, 352, 6, 12, 76⟩,
  ⟨357, 353, 4, 12, 74⟩,
  ⟨357, 356, 4, 12, 74⟩,
  ⟨357, 357, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange355Keys : erdos1011PriceS10A6L5StarRange355Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange355Domain 355 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange355Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange355Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange355 {R J : Nat}
    (hR : 355 ≤ R ∧ R < 358) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange355Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange355Keys erdos1011PriceS10A6L5StarRange355Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange355
