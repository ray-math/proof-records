import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange689Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange689Table : List Erdos1011PriceWitness := [
  ⟨689, 1, 8, 8, 46⟩,
  ⟨689, 16, 8, 8, 46⟩,
  ⟨689, 32, 8, 8, 46⟩,
  ⟨689, 33, 8, 10, 72⟩,
  ⟨689, 48, 8, 10, 72⟩,
  ⟨689, 128, 8, 8, 46⟩,
  ⟨689, 129, 8, 10, 72⟩,
  ⟨689, 144, 8, 10, 72⟩,
  ⟨689, 160, 8, 10, 72⟩,
  ⟨689, 161, 8, 10, 86⟩,
  ⟨689, 176, 8, 10, 86⟩,
  ⟨689, 512, 8, 8, 46⟩,
  ⟨689, 513, 8, 10, 72⟩,
  ⟨689, 528, 8, 10, 72⟩,
  ⟨689, 544, 8, 10, 72⟩,
  ⟨689, 545, 8, 10, 86⟩,
  ⟨689, 560, 8, 10, 86⟩,
  ⟨689, 640, 8, 10, 72⟩,
  ⟨689, 641, 8, 10, 86⟩,
  ⟨689, 656, 8, 10, 86⟩,
  ⟨689, 672, 6, 12, 80⟩,
  ⟨689, 673, 6, 12, 76⟩,
  ⟨689, 688, 6, 12, 76⟩,
  ⟨690, 2, 10, 6, 48⟩,
  ⟨690, 16, 10, 6, 48⟩,
  ⟨690, 18, 8, 8, 76⟩,
  ⟨690, 32, 8, 10, 50⟩,
  ⟨690, 34, 8, 10, 76⟩,
  ⟨690, 48, 8, 10, 76⟩,
  ⟨690, 50, 8, 10, 86⟩,
  ⟨690, 128, 8, 10, 50⟩,
  ⟨690, 130, 8, 10, 76⟩,
  ⟨690, 144, 8, 10, 76⟩,
  ⟨690, 146, 8, 10, 86⟩,
  ⟨690, 160, 8, 10, 76⟩,
  ⟨690, 162, 8, 10, 88⟩,
  ⟨690, 176, 8, 10, 88⟩,
  ⟨690, 178, 8, 12, 84⟩,
  ⟨690, 512, 8, 10, 50⟩,
  ⟨690, 514, 8, 10, 76⟩,
  ⟨690, 528, 8, 10, 76⟩,
  ⟨690, 530, 8, 10, 86⟩,
  ⟨690, 544, 8, 10, 76⟩,
  ⟨690, 546, 8, 10, 88⟩,
  ⟨690, 560, 8, 10, 88⟩,
  ⟨690, 562, 8, 12, 84⟩,
  ⟨690, 640, 8, 10, 76⟩,
  ⟨690, 642, 8, 10, 88⟩,
  ⟨690, 656, 8, 10, 88⟩,
  ⟨690, 658, 8, 12, 84⟩,
  ⟨690, 672, 6, 12, 76⟩,
  ⟨690, 674, 4, 12, 74⟩,
  ⟨690, 688, 4, 12, 74⟩,
  ⟨690, 690, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange689Keys : erdos1011PriceS10A6L5StarRange689Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange689Domain 689 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange689Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange689Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange689 {R J : Nat}
    (hR : 689 ≤ R ∧ R < 691) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange689Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange689Keys erdos1011PriceS10A6L5StarRange689Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange689
