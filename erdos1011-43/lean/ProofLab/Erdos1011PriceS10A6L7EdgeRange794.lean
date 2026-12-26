import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange794Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange794Table : List Erdos1011PriceWitness := [
  ⟨794, 2, 8, 6, 42⟩,
  ⟨794, 8, 8, 6, 44⟩,
  ⟨794, 10, 8, 8, 68⟩,
  ⟨794, 16, 8, 8, 44⟩,
  ⟨794, 18, 8, 8, 68⟩,
  ⟨794, 256, 8, 8, 44⟩,
  ⟨794, 258, 8, 8, 68⟩,
  ⟨794, 264, 8, 8, 70⟩,
  ⟨794, 266, 8, 10, 80⟩,
  ⟨794, 272, 8, 10, 70⟩,
  ⟨794, 274, 8, 10, 80⟩,
  ⟨794, 512, 8, 8, 44⟩,
  ⟨794, 514, 8, 8, 68⟩,
  ⟨794, 520, 8, 8, 70⟩,
  ⟨794, 522, 8, 10, 80⟩,
  ⟨794, 528, 8, 10, 70⟩,
  ⟨794, 530, 8, 10, 80⟩,
  ⟨794, 768, 6, 10, 64⟩,
  ⟨794, 770, 6, 10, 74⟩,
  ⟨794, 776, 6, 10, 74⟩,
  ⟨794, 778, 6, 10, 76⟩,
  ⟨794, 784, 6, 10, 74⟩,
  ⟨794, 786, 6, 10, 74⟩,
  ⟨795, 1, 6, 6, 48⟩,
  ⟨795, 2, 8, 6, 46⟩,
  ⟨795, 8, 8, 6, 46⟩,
  ⟨795, 9, 6, 6, 74⟩,
  ⟨795, 10, 6, 6, 76⟩,
  ⟨795, 16, 6, 6, 48⟩,
  ⟨795, 17, 6, 8, 72⟩,
  ⟨795, 18, 6, 6, 74⟩,
  ⟨795, 256, 6, 8, 46⟩,
  ⟨795, 257, 6, 8, 72⟩,
  ⟨795, 258, 6, 8, 72⟩,
  ⟨795, 264, 6, 8, 72⟩,
  ⟨795, 265, 6, 8, 88⟩,
  ⟨795, 266, 6, 8, 90⟩,
  ⟨795, 272, 6, 8, 72⟩,
  ⟨795, 273, 6, 8, 88⟩,
  ⟨795, 274, 6, 8, 88⟩,
  ⟨795, 512, 6, 8, 46⟩,
  ⟨795, 513, 6, 8, 72⟩,
  ⟨795, 514, 6, 8, 72⟩,
  ⟨795, 520, 6, 8, 72⟩,
  ⟨795, 521, 6, 8, 88⟩,
  ⟨795, 522, 6, 8, 90⟩,
  ⟨795, 528, 6, 8, 72⟩,
  ⟨795, 529, 6, 8, 88⟩,
  ⟨795, 530, 6, 8, 88⟩,
  ⟨795, 768, 6, 8, 72⟩,
  ⟨795, 769, 4, 10, 86⟩,
  ⟨795, 770, 6, 10, 88⟩,
  ⟨795, 776, 6, 10, 88⟩,
  ⟨795, 777, 4, 10, 90⟩,
  ⟨795, 778, 4, 10, 96⟩,
  ⟨795, 784, 4, 10, 86⟩,
  ⟨795, 785, 4, 10, 86⟩,
  ⟨795, 786, 4, 10, 90⟩,
  ⟨796, 4, 8, 6, 40⟩,
  ⟨796, 8, 8, 8, 40⟩,
  ⟨796, 16, 8, 6, 40⟩,
  ⟨796, 20, 8, 8, 64⟩,
  ⟨796, 256, 8, 8, 40⟩,
  ⟨796, 260, 8, 8, 66⟩,
  ⟨796, 264, 6, 10, 66⟩,
  ⟨796, 272, 8, 8, 66⟩,
  ⟨796, 276, 6, 10, 78⟩,
  ⟨796, 512, 8, 8, 40⟩,
  ⟨796, 516, 8, 8, 66⟩,
  ⟨796, 520, 6, 10, 66⟩,
  ⟨796, 528, 8, 8, 66⟩,
  ⟨796, 532, 6, 10, 78⟩,
  ⟨796, 768, 6, 10, 66⟩,
  ⟨796, 772, 6, 10, 76⟩,
  ⟨796, 776, 6, 10, 76⟩,
  ⟨796, 784, 6, 10, 76⟩,
  ⟨796, 788, 6, 10, 78⟩]

theorem erdos1011PriceS10A6L7EdgeRange794Keys : erdos1011PriceS10A6L7EdgeRange794Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange794Domain 794 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange794Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange794Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange794 {R J : Nat}
    (hR : 794 ≤ R ∧ R < 797) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange794Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange794Keys erdos1011PriceS10A6L7EdgeRange794Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange794
