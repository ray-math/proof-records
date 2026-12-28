import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange291Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange291Table : List Erdos1011PriceWitness := [
  ⟨291, 1, 10, 8, 42⟩,
  ⟨291, 2, 10, 10, 42⟩,
  ⟨291, 32, 10, 8, 40⟩,
  ⟨291, 33, 10, 10, 62⟩,
  ⟨291, 34, 10, 10, 62⟩,
  ⟨291, 256, 8, 10, 42⟩,
  ⟨291, 257, 8, 10, 60⟩,
  ⟨291, 258, 8, 12, 58⟩,
  ⟨291, 288, 8, 10, 60⟩,
  ⟨291, 289, 8, 12, 64⟩,
  ⟨291, 290, 8, 12, 62⟩,
  ⟨292, 4, 10, 10, 34⟩,
  ⟨292, 32, 10, 10, 34⟩,
  ⟨292, 36, 10, 10, 44⟩,
  ⟨292, 256, 10, 12, 32⟩,
  ⟨292, 260, 8, 12, 44⟩,
  ⟨292, 288, 8, 12, 44⟩,
  ⟨292, 292, 0, 12, 36⟩,
  ⟨293, 1, 10, 8, 42⟩,
  ⟨293, 4, 10, 8, 44⟩,
  ⟨293, 5, 10, 8, 64⟩,
  ⟨293, 32, 10, 8, 44⟩,
  ⟨293, 33, 10, 8, 64⟩,
  ⟨293, 36, 10, 8, 64⟩,
  ⟨293, 37, 10, 10, 64⟩,
  ⟨293, 256, 8, 12, 40⟩,
  ⟨293, 257, 8, 10, 60⟩,
  ⟨293, 260, 8, 12, 58⟩,
  ⟨293, 261, 8, 12, 62⟩,
  ⟨293, 288, 8, 12, 58⟩,
  ⟨293, 289, 8, 12, 62⟩,
  ⟨293, 292, 6, 12, 58⟩,
  ⟨293, 293, 0, 12, 48⟩,
  ⟨294, 2, 10, 10, 40⟩,
  ⟨294, 4, 10, 10, 40⟩,
  ⟨294, 32, 10, 8, 40⟩,
  ⟨294, 34, 10, 10, 60⟩,
  ⟨294, 36, 10, 10, 60⟩,
  ⟨294, 256, 10, 10, 40⟩,
  ⟨294, 258, 8, 10, 62⟩,
  ⟨294, 260, 8, 10, 62⟩,
  ⟨294, 288, 8, 10, 62⟩,
  ⟨294, 290, 8, 12, 64⟩,
  ⟨294, 292, 8, 12, 64⟩,
  ⟨295, 1, 10, 8, 48⟩,
  ⟨295, 2, 8, 10, 48⟩,
  ⟨295, 4, 8, 8, 50⟩,
  ⟨295, 5, 8, 8, 76⟩,
  ⟨295, 32, 10, 6, 48⟩,
  ⟨295, 33, 8, 8, 76⟩,
  ⟨295, 34, 8, 10, 74⟩,
  ⟨295, 36, 8, 8, 74⟩,
  ⟨295, 37, 8, 10, 86⟩,
  ⟨295, 256, 8, 10, 48⟩,
  ⟨295, 257, 8, 10, 74⟩,
  ⟨295, 258, 8, 10, 74⟩,
  ⟨295, 260, 8, 10, 74⟩,
  ⟨295, 261, 8, 10, 86⟩,
  ⟨295, 288, 8, 10, 74⟩,
  ⟨295, 289, 8, 10, 86⟩,
  ⟨295, 290, 8, 10, 86⟩,
  ⟨295, 292, 8, 10, 84⟩,
  ⟨295, 293, 8, 10, 84⟩,
  ⟨296, 8, 10, 8, 36⟩,
  ⟨296, 32, 10, 8, 36⟩,
  ⟨296, 40, 10, 10, 46⟩,
  ⟨296, 256, 8, 12, 32⟩,
  ⟨296, 264, 8, 12, 42⟩,
  ⟨296, 288, 8, 12, 42⟩,
  ⟨296, 296, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange291Keys : erdos1011PriceS10A6L7EdgeRange291Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange291Domain 291 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange291Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange291Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange291 {R J : Nat}
    (hR : 291 ≤ R ∧ R < 297) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange291Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange291Keys erdos1011PriceS10A6L7EdgeRange291Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange291
