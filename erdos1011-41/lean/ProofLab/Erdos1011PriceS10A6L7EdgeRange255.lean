import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange255Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange255Table : List Erdos1011PriceWitness := [
  ⟨255, 1, 4, 4, 48⟩,
  ⟨255, 2, 4, 4, 48⟩,
  ⟨255, 4, 4, 4, 48⟩,
  ⟨255, 5, 4, 6, 74⟩,
  ⟨255, 8, 4, 4, 48⟩,
  ⟨255, 9, 4, 6, 74⟩,
  ⟨255, 10, 4, 6, 74⟩,
  ⟨255, 16, 4, 4, 48⟩,
  ⟨255, 17, 4, 6, 74⟩,
  ⟨255, 18, 4, 6, 74⟩,
  ⟨255, 20, 4, 6, 74⟩,
  ⟨255, 21, 4, 8, 96⟩,
  ⟨255, 32, 4, 4, 48⟩,
  ⟨255, 33, 4, 6, 74⟩,
  ⟨255, 34, 4, 6, 74⟩,
  ⟨255, 36, 4, 6, 74⟩,
  ⟨255, 37, 4, 8, 96⟩,
  ⟨255, 40, 4, 6, 74⟩,
  ⟨255, 41, 4, 8, 96⟩,
  ⟨255, 42, 4, 8, 96⟩,
  ⟨255, 64, 4, 4, 48⟩,
  ⟨255, 66, 4, 6, 74⟩,
  ⟨255, 68, 4, 6, 74⟩,
  ⟨255, 72, 4, 6, 74⟩,
  ⟨255, 74, 4, 8, 96⟩,
  ⟨255, 80, 4, 6, 74⟩,
  ⟨255, 82, 4, 8, 96⟩,
  ⟨255, 84, 4, 8, 96⟩,
  ⟨255, 128, 4, 4, 48⟩,
  ⟨255, 129, 4, 6, 74⟩,
  ⟨255, 130, 4, 6, 74⟩,
  ⟨255, 132, 4, 6, 74⟩,
  ⟨255, 133, 4, 8, 96⟩,
  ⟨255, 136, 4, 6, 74⟩,
  ⟨255, 137, 4, 8, 96⟩,
  ⟨255, 138, 4, 8, 96⟩,
  ⟨255, 144, 4, 6, 74⟩,
  ⟨255, 145, 4, 8, 96⟩,
  ⟨255, 146, 4, 8, 96⟩,
  ⟨255, 148, 4, 8, 96⟩,
  ⟨255, 149, 4, 10, 114⟩,
  ⟨255, 160, 4, 6, 74⟩,
  ⟨255, 161, 4, 8, 96⟩,
  ⟨255, 162, 4, 8, 96⟩,
  ⟨255, 164, 4, 8, 96⟩,
  ⟨255, 165, 4, 10, 114⟩,
  ⟨255, 168, 4, 8, 96⟩,
  ⟨255, 169, 4, 10, 114⟩,
  ⟨255, 170, 4, 10, 114⟩,
  ⟨255, 192, 4, 6, 74⟩,
  ⟨255, 194, 4, 8, 96⟩,
  ⟨255, 196, 4, 8, 96⟩,
  ⟨255, 200, 4, 8, 96⟩,
  ⟨255, 202, 4, 10, 114⟩,
  ⟨255, 208, 4, 8, 96⟩,
  ⟨255, 210, 4, 10, 114⟩,
  ⟨255, 212, 4, 10, 114⟩,
  ⟨256, 256, 0, 12, 12⟩,
  ⟨257, 1, 10, 10, 28⟩,
  ⟨257, 256, 10, 12, 22⟩,
  ⟨257, 257, 0, 12, 24⟩,
  ⟨258, 2, 10, 10, 28⟩,
  ⟨258, 256, 10, 12, 22⟩,
  ⟨258, 258, 0, 12, 24⟩,
  ⟨259, 1, 10, 10, 32⟩,
  ⟨259, 2, 10, 10, 32⟩,
  ⟨259, 256, 10, 10, 32⟩,
  ⟨259, 257, 10, 12, 44⟩,
  ⟨259, 258, 10, 12, 44⟩,
  ⟨260, 4, 10, 10, 28⟩,
  ⟨260, 256, 10, 12, 22⟩,
  ⟨260, 260, 0, 12, 24⟩,
  ⟨261, 1, 10, 8, 36⟩,
  ⟨261, 4, 10, 8, 36⟩,
  ⟨261, 5, 10, 10, 46⟩,
  ⟨261, 256, 8, 12, 32⟩,
  ⟨261, 257, 8, 12, 42⟩,
  ⟨261, 260, 8, 12, 42⟩,
  ⟨261, 261, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange255Keys : erdos1011PriceS10A6L7EdgeRange255Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange255Domain 255 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange255Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange255Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange255 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 262) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange255Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange255Keys erdos1011PriceS10A6L7EdgeRange255Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange255
