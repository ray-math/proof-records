import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range465Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range465Table : List Erdos1011PriceWitness := [
  ⟨465, 1, 8, 8, 40⟩,
  ⟨465, 16, 8, 8, 40⟩,
  ⟨465, 64, 8, 8, 40⟩,
  ⟨465, 65, 8, 8, 64⟩,
  ⟨465, 80, 8, 8, 64⟩,
  ⟨465, 128, 8, 8, 40⟩,
  ⟨465, 129, 8, 8, 64⟩,
  ⟨465, 144, 8, 8, 64⟩,
  ⟨465, 192, 8, 8, 64⟩,
  ⟨465, 193, 8, 8, 72⟩,
  ⟨465, 208, 8, 8, 72⟩,
  ⟨465, 256, 8, 8, 40⟩,
  ⟨465, 257, 8, 8, 64⟩,
  ⟨465, 272, 8, 8, 64⟩,
  ⟨465, 320, 8, 8, 64⟩,
  ⟨465, 321, 8, 8, 72⟩,
  ⟨465, 336, 8, 8, 72⟩,
  ⟨465, 384, 8, 8, 64⟩,
  ⟨465, 385, 8, 8, 72⟩,
  ⟨465, 400, 8, 8, 72⟩,
  ⟨465, 448, 6, 8, 68⟩,
  ⟨465, 449, 6, 8, 60⟩,
  ⟨465, 464, 6, 8, 60⟩,
  ⟨466, 2, 8, 6, 40⟩,
  ⟨466, 16, 8, 6, 40⟩,
  ⟨466, 18, 8, 8, 64⟩,
  ⟨466, 64, 8, 8, 40⟩,
  ⟨466, 66, 8, 8, 64⟩,
  ⟨466, 80, 8, 8, 64⟩,
  ⟨466, 82, 8, 8, 72⟩,
  ⟨466, 128, 8, 8, 40⟩,
  ⟨466, 130, 8, 8, 64⟩,
  ⟨466, 144, 8, 8, 64⟩,
  ⟨466, 146, 8, 8, 72⟩,
  ⟨466, 192, 8, 8, 64⟩,
  ⟨466, 194, 8, 8, 72⟩,
  ⟨466, 208, 8, 8, 72⟩,
  ⟨466, 210, 8, 8, 64⟩,
  ⟨466, 256, 8, 8, 40⟩,
  ⟨466, 258, 8, 8, 64⟩,
  ⟨466, 272, 8, 8, 64⟩,
  ⟨466, 274, 8, 8, 72⟩,
  ⟨466, 320, 8, 8, 64⟩,
  ⟨466, 322, 8, 8, 72⟩,
  ⟨466, 336, 8, 8, 72⟩,
  ⟨466, 338, 8, 8, 64⟩,
  ⟨466, 384, 8, 8, 64⟩,
  ⟨466, 386, 8, 8, 72⟩,
  ⟨466, 400, 8, 8, 72⟩,
  ⟨466, 402, 8, 8, 64⟩,
  ⟨466, 448, 6, 8, 64⟩,
  ⟨466, 450, 4, 8, 58⟩,
  ⟨466, 464, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range465Keys : erdos1011PriceS10A4L5Range465Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range465Domain 465 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range465Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range465Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range465 {R J : Nat}
    (hR : 465 ≤ R ∧ R < 467) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range465Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range465Keys erdos1011PriceS10A4L5Range465Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range465
