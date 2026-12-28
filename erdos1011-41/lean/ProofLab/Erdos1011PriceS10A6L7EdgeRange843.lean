import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange843Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange843Table : List Erdos1011PriceWitness := [
  ⟨843, 1, 6, 8, 48⟩,
  ⟨843, 2, 8, 6, 46⟩,
  ⟨843, 8, 8, 4, 46⟩,
  ⟨843, 9, 6, 8, 74⟩,
  ⟨843, 10, 6, 6, 76⟩,
  ⟨843, 64, 8, 6, 48⟩,
  ⟨843, 66, 6, 6, 76⟩,
  ⟨843, 72, 6, 6, 74⟩,
  ⟨843, 74, 6, 8, 90⟩,
  ⟨843, 256, 6, 8, 48⟩,
  ⟨843, 257, 6, 8, 74⟩,
  ⟨843, 258, 6, 8, 74⟩,
  ⟨843, 264, 6, 8, 74⟩,
  ⟨843, 265, 6, 8, 90⟩,
  ⟨843, 266, 6, 8, 90⟩,
  ⟨843, 320, 6, 8, 74⟩,
  ⟨843, 322, 6, 8, 90⟩,
  ⟨843, 328, 6, 8, 88⟩,
  ⟨843, 330, 6, 8, 96⟩,
  ⟨843, 512, 6, 8, 48⟩,
  ⟨843, 513, 6, 8, 74⟩,
  ⟨843, 514, 6, 8, 74⟩,
  ⟨843, 520, 6, 8, 74⟩,
  ⟨843, 521, 6, 8, 90⟩,
  ⟨843, 522, 6, 8, 90⟩,
  ⟨843, 576, 6, 8, 74⟩,
  ⟨843, 578, 6, 8, 90⟩,
  ⟨843, 584, 6, 8, 88⟩,
  ⟨843, 586, 6, 8, 96⟩,
  ⟨843, 768, 6, 8, 74⟩,
  ⟨843, 769, 4, 10, 86⟩,
  ⟨843, 770, 6, 10, 90⟩,
  ⟨843, 776, 6, 8, 90⟩,
  ⟨843, 777, 4, 10, 92⟩,
  ⟨843, 778, 6, 10, 96⟩,
  ⟨843, 832, 6, 10, 90⟩,
  ⟨843, 834, 4, 10, 96⟩,
  ⟨843, 840, 6, 10, 94⟩,
  ⟨843, 842, 6, 10, 92⟩,
  ⟨844, 4, 8, 8, 40⟩,
  ⟨844, 8, 8, 8, 40⟩,
  ⟨844, 64, 8, 6, 40⟩,
  ⟨844, 68, 8, 8, 64⟩,
  ⟨844, 72, 8, 8, 64⟩,
  ⟨844, 256, 8, 8, 40⟩,
  ⟨844, 260, 8, 8, 68⟩,
  ⟨844, 264, 8, 8, 68⟩,
  ⟨844, 320, 8, 8, 66⟩,
  ⟨844, 324, 6, 10, 78⟩,
  ⟨844, 328, 6, 10, 78⟩,
  ⟨844, 512, 8, 8, 40⟩,
  ⟨844, 516, 8, 8, 68⟩,
  ⟨844, 520, 8, 8, 68⟩,
  ⟨844, 576, 8, 8, 66⟩,
  ⟨844, 580, 6, 10, 78⟩,
  ⟨844, 584, 6, 10, 78⟩,
  ⟨844, 768, 6, 10, 66⟩,
  ⟨844, 772, 6, 10, 76⟩,
  ⟨844, 776, 6, 10, 76⟩,
  ⟨844, 832, 6, 10, 76⟩,
  ⟨844, 836, 6, 10, 76⟩,
  ⟨844, 840, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange843Keys : erdos1011PriceS10A6L7EdgeRange843Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange843Domain 843 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange843Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange843Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange843 {R J : Nat}
    (hR : 843 ≤ R ∧ R < 845) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange843Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange843Keys erdos1011PriceS10A6L7EdgeRange843Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange843
