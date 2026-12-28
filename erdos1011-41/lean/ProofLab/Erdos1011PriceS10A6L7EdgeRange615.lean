import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange615Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange615Table : List Erdos1011PriceWitness := [
  ⟨615, 1, 8, 8, 48⟩,
  ⟨615, 2, 8, 8, 48⟩,
  ⟨615, 4, 8, 6, 48⟩,
  ⟨615, 5, 6, 8, 80⟩,
  ⟨615, 32, 8, 6, 48⟩,
  ⟨615, 33, 6, 8, 80⟩,
  ⟨615, 34, 6, 8, 80⟩,
  ⟨615, 36, 6, 8, 80⟩,
  ⟨615, 37, 6, 8, 96⟩,
  ⟨615, 64, 8, 8, 48⟩,
  ⟨615, 66, 6, 8, 80⟩,
  ⟨615, 68, 6, 8, 80⟩,
  ⟨615, 512, 8, 8, 48⟩,
  ⟨615, 513, 6, 8, 80⟩,
  ⟨615, 514, 6, 8, 80⟩,
  ⟨615, 516, 6, 8, 80⟩,
  ⟨615, 517, 6, 10, 96⟩,
  ⟨615, 544, 6, 8, 80⟩,
  ⟨615, 545, 6, 10, 96⟩,
  ⟨615, 546, 6, 10, 96⟩,
  ⟨615, 548, 6, 8, 96⟩,
  ⟨615, 549, 6, 10, 102⟩,
  ⟨615, 576, 6, 8, 80⟩,
  ⟨615, 578, 6, 10, 96⟩,
  ⟨615, 580, 6, 10, 96⟩,
  ⟨616, 8, 10, 8, 40⟩,
  ⟨616, 32, 10, 8, 42⟩,
  ⟨616, 40, 10, 10, 62⟩,
  ⟨616, 64, 10, 10, 42⟩,
  ⟨616, 72, 10, 10, 62⟩,
  ⟨616, 512, 8, 10, 42⟩,
  ⟨616, 520, 8, 10, 60⟩,
  ⟨616, 544, 8, 10, 60⟩,
  ⟨616, 552, 8, 12, 64⟩,
  ⟨616, 576, 8, 12, 58⟩,
  ⟨616, 584, 8, 12, 62⟩,
  ⟨617, 1, 8, 8, 50⟩,
  ⟨617, 8, 10, 6, 48⟩,
  ⟨617, 9, 8, 8, 74⟩,
  ⟨617, 32, 10, 8, 48⟩,
  ⟨617, 33, 8, 8, 76⟩,
  ⟨617, 40, 8, 8, 76⟩,
  ⟨617, 41, 8, 10, 86⟩,
  ⟨617, 64, 8, 10, 48⟩,
  ⟨617, 72, 8, 10, 74⟩,
  ⟨617, 512, 8, 10, 48⟩,
  ⟨617, 513, 8, 10, 74⟩,
  ⟨617, 520, 8, 10, 74⟩,
  ⟨617, 521, 8, 10, 84⟩,
  ⟨617, 544, 8, 10, 74⟩,
  ⟨617, 545, 8, 10, 86⟩,
  ⟨617, 552, 8, 10, 86⟩,
  ⟨617, 553, 8, 10, 84⟩,
  ⟨617, 576, 8, 10, 74⟩,
  ⟨617, 584, 8, 10, 86⟩,
  ⟨618, 2, 10, 6, 50⟩,
  ⟨618, 8, 10, 6, 50⟩,
  ⟨618, 10, 10, 8, 78⟩,
  ⟨618, 32, 10, 8, 52⟩,
  ⟨618, 34, 10, 8, 80⟩,
  ⟨618, 40, 10, 8, 82⟩,
  ⟨618, 42, 10, 8, 92⟩,
  ⟨618, 64, 10, 8, 52⟩,
  ⟨618, 66, 10, 8, 82⟩,
  ⟨618, 72, 10, 8, 80⟩,
  ⟨618, 74, 10, 8, 92⟩,
  ⟨618, 512, 8, 10, 48⟩,
  ⟨618, 514, 8, 10, 74⟩,
  ⟨618, 520, 8, 10, 74⟩,
  ⟨618, 522, 8, 10, 84⟩,
  ⟨618, 544, 8, 10, 74⟩,
  ⟨618, 546, 6, 10, 84⟩,
  ⟨618, 552, 6, 10, 86⟩,
  ⟨618, 554, 8, 10, 82⟩,
  ⟨618, 576, 8, 10, 74⟩,
  ⟨618, 578, 6, 10, 86⟩,
  ⟨618, 584, 6, 10, 84⟩,
  ⟨618, 586, 8, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange615Keys : erdos1011PriceS10A6L7EdgeRange615Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange615Domain 615 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange615Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange615Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange615 {R J : Nat}
    (hR : 615 ≤ R ∧ R < 619) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange615Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange615Keys erdos1011PriceS10A6L7EdgeRange615Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange615
