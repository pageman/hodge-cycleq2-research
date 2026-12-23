import CycleQ2Preamble

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

noncomputable section

open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial
open scoped BigOperators

namespace HodgeComputer.CycleQ2

lemma contrib_hExp_3_0 : contrib hExp (S6.mk 0 0 9 6 0 13) 3 = [] := by rfl
lemma contrib_hExp_3_1 : contrib hExp (S6.mk 0 0 9 6 6 7) 3 = [] := by rfl
lemma contrib_hExp_3_2 : contrib hExp (S6.mk 0 0 9 6 12 1) 3 = [] := by rfl
lemma contrib_hExp_3_3 : contrib hExp (S6.mk 0 0 9 12 0 7) 3 = [] := by rfl
lemma contrib_hExp_3_4 : contrib hExp (S6.mk 0 0 9 12 6 1) 3 = [] := by rfl
lemma contrib_hExp_3_5 : contrib hExp (S6.mk 0 0 9 18 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_6 : contrib hExp (S6.mk 0 0 11 6 8 3) 3 = [] := by rfl
lemma contrib_hExp_3_7 : contrib hExp (S6.mk 0 0 11 12 2 3) 3 = [] := by rfl
lemma contrib_hExp_3_8 : contrib hExp (S6.mk 0 0 15 6 0 7) 3 = [(S6.mk 0 0 3 5 0 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_9 : contrib hExp (S6.mk 0 0 15 6 6 1) 3 = [] := by rfl
lemma contrib_hExp_3_10 : contrib hExp (S6.mk 0 0 17 6 2 3) 3 = [(S6.mk 0 0 5 5 2 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_11 : contrib hExp (S6.mk 0 0 21 6 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_12 : contrib hExp (S6.mk 0 1 12 4 1 10) 3 = [(S6.mk 0 1 0 3 1 8, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_13 : contrib hExp (S6.mk 0 1 14 4 3 6) 3 = [(S6.mk 0 1 2 3 3 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_14 : contrib hExp (S6.mk 0 1 16 4 5 2) 3 = [(S6.mk 0 1 4 3 5 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_15 : contrib hExp (S6.mk 0 1 18 4 1 4) 3 = [(S6.mk 0 1 6 3 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_16 : contrib hExp (S6.mk 0 2 11 2 4 9) 3 = [] := by rfl
lemma contrib_hExp_3_17 : contrib hExp (S6.mk 0 2 11 2 10 3) 3 = [] := by rfl
lemma contrib_hExp_3_18 : contrib hExp (S6.mk 0 2 11 8 4 3) 3 = [] := by rfl
lemma contrib_hExp_3_19 : contrib hExp (S6.mk 0 2 13 2 0 11) 3 = [(S6.mk 0 2 1 1 0 9, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_20 : contrib hExp (S6.mk 0 2 15 2 2 7) 3 = [(S6.mk 0 2 3 1 2 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_21 : contrib hExp (S6.mk 0 2 17 2 4 3) 3 = [(S6.mk 0 2 5 1 4 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_22 : contrib hExp (S6.mk 0 2 19 2 0 5) 3 = [(S6.mk 0 2 7 1 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_23 : contrib hExp (S6.mk 0 3 10 6 1 8) 3 = [] := by rfl
lemma contrib_hExp_3_24 : contrib hExp (S6.mk 0 3 10 12 1 2) 3 = [] := by rfl
lemma contrib_hExp_3_25 : contrib hExp (S6.mk 0 3 12 6 3 4) 3 = [(S6.mk 0 3 0 5 3 2, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_26 : contrib hExp (S6.mk 0 3 16 6 1 2) 3 = [(S6.mk 0 3 4 5 1 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_27 : contrib hExp (S6.mk 0 4 11 4 6 3) 3 = [] := by rfl
lemma contrib_hExp_3_28 : contrib hExp (S6.mk 0 4 13 4 2 5) 3 = [(S6.mk 0 4 1 3 2 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_29 : contrib hExp (S6.mk 0 4 17 4 0 3) 3 = [(S6.mk 0 4 5 3 0 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_30 : contrib hExp (S6.mk 0 5 10 2 3 8) 3 = [] := by rfl
lemma contrib_hExp_3_31 : contrib hExp (S6.mk 0 5 12 2 5 4) 3 = [(S6.mk 0 5 0 1 5 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_32 : contrib hExp (S6.mk 0 5 14 2 1 6) 3 = [(S6.mk 0 5 2 1 1 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_33 : contrib hExp (S6.mk 0 5 16 2 3 2) 3 = [(S6.mk 0 5 4 1 3 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_34 : contrib hExp (S6.mk 0 6 9 6 0 7) 3 = [] := by rfl
lemma contrib_hExp_3_35 : contrib hExp (S6.mk 0 6 9 6 6 1) 3 = [] := by rfl
lemma contrib_hExp_3_36 : contrib hExp (S6.mk 0 6 9 12 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_37 : contrib hExp (S6.mk 0 6 11 6 2 3) 3 = [] := by rfl
lemma contrib_hExp_3_38 : contrib hExp (S6.mk 0 7 10 4 5 2) 3 = [] := by rfl
lemma contrib_hExp_3_39 : contrib hExp (S6.mk 0 7 12 4 1 4) 3 = [(S6.mk 0 7 0 3 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_40 : contrib hExp (S6.mk 0 8 11 2 4 3) 3 = [] := by rfl
lemma contrib_hExp_3_41 : contrib hExp (S6.mk 0 8 13 2 0 5) 3 = [(S6.mk 0 8 1 1 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_42 : contrib hExp (S6.mk 0 12 9 6 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_43 : contrib hExp (S6.mk 1 0 12 7 0 8) 3 = [(S6.mk 1 0 0 6 0 6, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_44 : contrib hExp (S6.mk 1 0 12 7 6 2) 3 = [(S6.mk 1 0 0 6 6 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_45 : contrib hExp (S6.mk 1 0 14 7 2 4) 3 = [(S6.mk 1 0 2 6 2 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_46 : contrib hExp (S6.mk 1 0 18 7 0 2) 3 = [(S6.mk 1 0 6 6 0 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_47 : contrib hExp (S6.mk 1 1 13 5 5 3) 3 = [(S6.mk 1 1 1 4 5 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_48 : contrib hExp (S6.mk 1 1 15 5 1 5) 3 = [(S6.mk 1 1 3 4 1 3, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_49 : contrib hExp (S6.mk 1 2 12 3 2 8) 3 = [(S6.mk 1 2 0 2 2 6, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_50 : contrib hExp (S6.mk 1 2 12 9 2 2) 3 = [(S6.mk 1 2 0 8 2 0, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_51 : contrib hExp (S6.mk 1 2 14 3 4 4) 3 = [(S6.mk 1 2 2 2 4 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_52 : contrib hExp (S6.mk 1 2 18 3 2 2) 3 = [(S6.mk 1 2 6 2 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_53 : contrib hExp (S6.mk 1 3 7 1 7 9) 3 = [] := by rfl
lemma contrib_hExp_3_54 : contrib hExp (S6.mk 1 3 7 1 13 3) 3 = [] := by rfl
lemma contrib_hExp_3_55 : contrib hExp (S6.mk 1 3 7 7 7 3) 3 = [] := by rfl
lemma contrib_hExp_3_56 : contrib hExp (S6.mk 1 3 9 1 3 11) 3 = [] := by rfl
lemma contrib_hExp_3_57 : contrib hExp (S6.mk 1 3 9 1 9 5) 3 = [] := by rfl
lemma contrib_hExp_3_58 : contrib hExp (S6.mk 1 3 9 7 3 5) 3 = [] := by rfl
lemma contrib_hExp_3_59 : contrib hExp (S6.mk 1 3 11 1 5 7) 3 = [] := by rfl
lemma contrib_hExp_3_60 : contrib hExp (S6.mk 1 3 11 1 11 1) 3 = [] := by rfl
lemma contrib_hExp_3_61 : contrib hExp (S6.mk 1 3 11 7 5 1) 3 = [] := by rfl
lemma contrib_hExp_3_62 : contrib hExp (S6.mk 1 3 13 1 1 9) 3 = [] := by rfl
lemma contrib_hExp_3_63 : contrib hExp (S6.mk 1 3 13 1 7 3) 3 = [] := by rfl
lemma contrib_hExp_3_64 : contrib hExp (S6.mk 1 3 13 7 1 3) 3 = [(S6.mk 1 3 1 6 1 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_65 : contrib hExp (S6.mk 1 3 15 1 3 5) 3 = [] := by rfl
lemma contrib_hExp_3_66 : contrib hExp (S6.mk 1 3 17 1 5 1) 3 = [] := by rfl
lemma contrib_hExp_3_67 : contrib hExp (S6.mk 1 4 8 5 6 4) 3 = [] := by rfl
lemma contrib_hExp_3_68 : contrib hExp (S6.mk 1 4 10 5 2 6) 3 = [] := by rfl
lemma contrib_hExp_3_69 : contrib hExp (S6.mk 1 4 12 5 4 2) 3 = [(S6.mk 1 4 0 4 4 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_70 : contrib hExp (S6.mk 1 5 7 3 3 9) 3 = [] := by rfl
lemma contrib_hExp_3_71 : contrib hExp (S6.mk 1 5 7 3 9 3) 3 = [] := by rfl
lemma contrib_hExp_3_72 : contrib hExp (S6.mk 1 5 7 9 3 3) 3 = [] := by rfl
lemma contrib_hExp_3_73 : contrib hExp (S6.mk 1 5 9 3 5 5) 3 = [] := by rfl
lemma contrib_hExp_3_74 : contrib hExp (S6.mk 1 5 11 3 1 7) 3 = [] := by rfl
lemma contrib_hExp_3_75 : contrib hExp (S6.mk 1 5 11 3 7 1) 3 = [] := by rfl
lemma contrib_hExp_3_76 : contrib hExp (S6.mk 1 5 11 9 1 1) 3 = [] := by rfl
lemma contrib_hExp_3_77 : contrib hExp (S6.mk 1 5 13 3 3 3) 3 = [(S6.mk 1 5 1 2 3 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_78 : contrib hExp (S6.mk 1 5 17 3 1 1) 3 = [] := by rfl
lemma contrib_hExp_3_79 : contrib hExp (S6.mk 1 6 6 1 6 8) 3 = [] := by rfl
lemma contrib_hExp_3_80 : contrib hExp (S6.mk 1 6 6 1 12 2) 3 = [] := by rfl
lemma contrib_hExp_3_81 : contrib hExp (S6.mk 1 6 6 7 6 2) 3 = [] := by rfl
lemma contrib_hExp_3_82 : contrib hExp (S6.mk 1 6 8 1 2 10) 3 = [] := by rfl
lemma contrib_hExp_3_83 : contrib hExp (S6.mk 1 6 8 1 8 4) 3 = [] := by rfl
lemma contrib_hExp_3_84 : contrib hExp (S6.mk 1 6 8 7 2 4) 3 = [] := by rfl
lemma contrib_hExp_3_85 : contrib hExp (S6.mk 1 6 10 1 4 6) 3 = [] := by rfl
lemma contrib_hExp_3_86 : contrib hExp (S6.mk 1 6 10 1 10 0) 3 = [] := by rfl
lemma contrib_hExp_3_87 : contrib hExp (S6.mk 1 6 10 7 4 0) 3 = [] := by rfl
lemma contrib_hExp_3_88 : contrib hExp (S6.mk 1 6 12 1 6 2) 3 = [] := by rfl
lemma contrib_hExp_3_89 : contrib hExp (S6.mk 1 6 14 1 2 4) 3 = [] := by rfl
lemma contrib_hExp_3_90 : contrib hExp (S6.mk 1 7 7 5 5 3) 3 = [] := by rfl
lemma contrib_hExp_3_91 : contrib hExp (S6.mk 1 7 9 5 1 5) 3 = [] := by rfl
lemma contrib_hExp_3_92 : contrib hExp (S6.mk 1 7 11 5 3 1) 3 = [] := by rfl
lemma contrib_hExp_3_93 : contrib hExp (S6.mk 1 8 6 3 2 8) 3 = [] := by rfl
lemma contrib_hExp_3_94 : contrib hExp (S6.mk 1 8 6 3 8 2) 3 = [] := by rfl
lemma contrib_hExp_3_95 : contrib hExp (S6.mk 1 8 6 9 2 2) 3 = [] := by rfl
lemma contrib_hExp_3_96 : contrib hExp (S6.mk 1 8 8 3 4 4) 3 = [] := by rfl
lemma contrib_hExp_3_97 : contrib hExp (S6.mk 1 8 10 3 6 0) 3 = [] := by rfl
lemma contrib_hExp_3_98 : contrib hExp (S6.mk 1 8 12 3 2 2) 3 = [(S6.mk 1 8 0 2 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_99 : contrib hExp (S6.mk 1 9 7 1 1 9) 3 = [] := by rfl
lemma contrib_hExp_3_100 : contrib hExp (S6.mk 1 9 9 1 3 5) 3 = [] := by rfl
lemma contrib_hExp_3_101 : contrib hExp (S6.mk 1 9 11 1 5 1) 3 = [] := by rfl
lemma contrib_hExp_3_102 : contrib hExp (S6.mk 1 9 13 1 1 3) 3 = [] := by rfl
lemma contrib_hExp_3_103 : contrib hExp (S6.mk 1 10 6 5 4 2) 3 = [] := by rfl
lemma contrib_hExp_3_104 : contrib hExp (S6.mk 1 10 10 5 2 0) 3 = [] := by rfl
lemma contrib_hExp_3_105 : contrib hExp (S6.mk 1 11 7 3 3 3) 3 = [] := by rfl
lemma contrib_hExp_3_106 : contrib hExp (S6.mk 1 11 11 3 1 1) 3 = [] := by rfl
lemma contrib_hExp_3_107 : contrib hExp (S6.mk 1 12 8 1 2 4) 3 = [] := by rfl
lemma contrib_hExp_3_108 : contrib hExp (S6.mk 1 14 6 3 2 2) 3 = [] := by rfl
lemma contrib_hExp_3_109 : contrib hExp (S6.mk 2 0 9 2 6 9) 3 = [] := by rfl
lemma contrib_hExp_3_110 : contrib hExp (S6.mk 2 0 9 8 6 3) 3 = [] := by rfl
lemma contrib_hExp_3_111 : contrib hExp (S6.mk 2 0 11 2 2 11) 3 = [] := by rfl
lemma contrib_hExp_3_112 : contrib hExp (S6.mk 2 0 11 8 2 5) 3 = [] := by rfl
lemma contrib_hExp_3_113 : contrib hExp (S6.mk 2 0 13 2 4 7) 3 = [(S6.mk 2 0 1 1 4 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_114 : contrib hExp (S6.mk 2 0 13 2 10 1) 3 = [] := by rfl
lemma contrib_hExp_3_115 : contrib hExp (S6.mk 2 0 15 2 6 3) 3 = [(S6.mk 2 0 3 1 6 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_116 : contrib hExp (S6.mk 2 0 17 2 2 5) 3 = [(S6.mk 2 0 5 1 2 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_117 : contrib hExp (S6.mk 2 1 12 6 1 6) 3 = [(S6.mk 0 0 3 5 0 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 3 5 0 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 0 5 1 4, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_118 : contrib hExp (S6.mk 2 1 14 6 3 2) 3 = [(S6.mk 0 0 5 5 2 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 5 5 2 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 2 5 3 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_119 : contrib hExp (S6.mk 2 2 9 4 2 9) 3 = [(S6.mk 0 1 0 3 1 8, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 3 1 8, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_120 : contrib hExp (S6.mk 2 2 9 4 8 3) 3 = [(S6.mk 0 1 0 3 7 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 3 7 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_121 : contrib hExp (S6.mk 2 2 9 10 2 3) 3 = [(S6.mk 0 1 0 9 1 2, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 9 1 2, 9, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_122 : contrib hExp (S6.mk 2 2 11 4 4 5) 3 = [(S6.mk 0 1 2 3 3 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 2 3 3 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_123 : contrib hExp (S6.mk 2 2 13 4 6 1) 3 = [(S6.mk 0 1 4 3 5 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 4 3 5 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_124 : contrib hExp (S6.mk 2 2 15 4 2 3) 3 = [(S6.mk 0 1 6 3 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 6 3 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 3 3 2 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_125 : contrib hExp (S6.mk 2 3 8 2 5 8) 3 = [] := by rfl
lemma contrib_hExp_3_126 : contrib hExp (S6.mk 2 3 8 2 11 2) 3 = [] := by rfl
lemma contrib_hExp_3_127 : contrib hExp (S6.mk 2 3 8 8 5 2) 3 = [] := by rfl
lemma contrib_hExp_3_128 : contrib hExp (S6.mk 2 3 10 2 1 10) 3 = [(S6.mk 0 2 1 1 0 9, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 1 1 0 9, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_129 : contrib hExp (S6.mk 2 3 10 2 7 4) 3 = [(S6.mk 0 2 1 1 6 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 1 1 6 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_130 : contrib hExp (S6.mk 2 3 12 2 3 6) 3 = [(S6.mk 0 2 3 1 2 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 3 1 2 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 0 1 3 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_131 : contrib hExp (S6.mk 2 3 14 2 5 2) 3 = [(S6.mk 0 2 5 1 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 5 1 4 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 2 1 5 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_132 : contrib hExp (S6.mk 2 3 16 2 1 4) 3 = [(S6.mk 0 2 7 1 0 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 7 1 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 4 1 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_133 : contrib hExp (S6.mk 2 4 7 6 2 7) 3 = [] := by rfl
lemma contrib_hExp_3_134 : contrib hExp (S6.mk 2 4 7 6 8 1) 3 = [] := by rfl
lemma contrib_hExp_3_135 : contrib hExp (S6.mk 2 4 9 6 4 3) 3 = [(S6.mk 0 3 0 5 3 2, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 0 5 3 2, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_136 : contrib hExp (S6.mk 2 4 13 6 2 1) 3 = [(S6.mk 0 3 4 5 1 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 4 5 1 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_137 : contrib hExp (S6.mk 2 5 8 4 7 2) 3 = [] := by rfl
lemma contrib_hExp_3_138 : contrib hExp (S6.mk 2 5 14 4 1 2) 3 = [(S6.mk 0 4 5 3 0 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 5 3 0 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 2 3 1 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_139 : contrib hExp (S6.mk 2 6 7 2 10 1) 3 = [] := by rfl
lemma contrib_hExp_3_140 : contrib hExp (S6.mk 2 6 7 8 4 1) 3 = [] := by rfl
lemma contrib_hExp_3_141 : contrib hExp (S6.mk 2 6 9 2 6 3) 3 = [(S6.mk 0 5 0 1 5 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 0 1 5 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_142 : contrib hExp (S6.mk 2 6 11 2 2 5) 3 = [(S6.mk 0 5 2 1 1 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 2 1 1 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_143 : contrib hExp (S6.mk 2 6 13 2 4 1) 3 = [(S6.mk 0 5 4 1 3 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 4 1 3 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_144 : contrib hExp (S6.mk 2 7 6 6 1 6) 3 = [] := by rfl
lemma contrib_hExp_3_145 : contrib hExp (S6.mk 2 7 6 6 7 0) 3 = [] := by rfl
lemma contrib_hExp_3_146 : contrib hExp (S6.mk 2 7 6 12 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_147 : contrib hExp (S6.mk 2 7 8 6 3 2) 3 = [] := by rfl
lemma contrib_hExp_3_148 : contrib hExp (S6.mk 2 9 6 2 3 6) 3 = [] := by rfl
lemma contrib_hExp_3_149 : contrib hExp (S6.mk 2 9 6 2 9 0) 3 = [] := by rfl
lemma contrib_hExp_3_150 : contrib hExp (S6.mk 2 9 6 8 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_151 : contrib hExp (S6.mk 2 9 8 2 5 2) 3 = [] := by rfl
lemma contrib_hExp_3_152 : contrib hExp (S6.mk 2 9 12 2 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_153 : contrib hExp (S6.mk 2 10 7 6 2 1) 3 = [] := by rfl
lemma contrib_hExp_3_154 : contrib hExp (S6.mk 2 11 6 4 5 0) 3 = [] := by rfl
lemma contrib_hExp_3_155 : contrib hExp (S6.mk 2 11 8 4 1 2) 3 = [] := by rfl
lemma contrib_hExp_3_156 : contrib hExp (S6.mk 2 12 7 2 4 1) 3 = [] := by rfl
lemma contrib_hExp_3_157 : contrib hExp (S6.mk 2 15 6 2 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_158 : contrib hExp (S6.mk 3 0 12 3 6 4) 3 = [(S6.mk 3 0 0 2 6 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_159 : contrib hExp (S6.mk 3 1 9 1 1 13) 3 = [] := by rfl
lemma contrib_hExp_3_160 : contrib hExp (S6.mk 3 1 9 1 7 7) 3 = [] := by rfl
lemma contrib_hExp_3_161 : contrib hExp (S6.mk 3 1 9 1 13 1) 3 = [] := by rfl
lemma contrib_hExp_3_162 : contrib hExp (S6.mk 3 1 9 7 1 7) 3 = [(S6.mk 1 0 0 6 0 6, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 6 0 6, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_163 : contrib hExp (S6.mk 3 1 9 7 7 1) 3 = [(S6.mk 1 0 0 6 6 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 6 6 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_164 : contrib hExp (S6.mk 3 1 9 13 1 1) 3 = [(S6.mk 1 0 0 12 0 0, 12, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 12 0 0, 12, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_165 : contrib hExp (S6.mk 3 1 15 1 7 1) 3 = [] := by rfl
lemma contrib_hExp_3_166 : contrib hExp (S6.mk 3 3 11 3 5 3) 3 = [(S6.mk 1 2 2 2 4 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 2 2 4 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_167 : contrib hExp (S6.mk 3 3 15 3 3 1) 3 = [(S6.mk 1 2 6 2 2 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 6 2 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_168 : contrib hExp (S6.mk 4 0 9 4 6 5) 3 = [] := by rfl
lemma contrib_hExp_3_169 : contrib hExp (S6.mk 4 0 11 4 2 7) 3 = [] := by rfl
lemma contrib_hExp_3_170 : contrib hExp (S6.mk 4 0 11 4 8 1) 3 = [] := by rfl
lemma contrib_hExp_3_171 : contrib hExp (S6.mk 4 0 11 10 2 1) 3 = [] := by rfl
lemma contrib_hExp_3_172 : contrib hExp (S6.mk 4 0 17 4 2 1) 3 = [] := by rfl
lemma contrib_hExp_3_173 : contrib hExp (S6.mk 4 1 6 2 7 8) 3 = [] := by rfl
lemma contrib_hExp_3_174 : contrib hExp (S6.mk 4 1 6 2 13 2) 3 = [] := by rfl
lemma contrib_hExp_3_175 : contrib hExp (S6.mk 4 1 6 8 7 2) 3 = [] := by rfl
lemma contrib_hExp_3_176 : contrib hExp (S6.mk 4 1 8 2 3 10) 3 = [] := by rfl
lemma contrib_hExp_3_177 : contrib hExp (S6.mk 4 1 8 2 9 4) 3 = [] := by rfl
lemma contrib_hExp_3_178 : contrib hExp (S6.mk 4 1 8 8 3 4) 3 = [] := by rfl
lemma contrib_hExp_3_179 : contrib hExp (S6.mk 4 1 10 2 5 6) 3 = [(S6.mk 2 0 1 1 4 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 1 1 4 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_180 : contrib hExp (S6.mk 4 1 10 2 11 0) 3 = [] := by rfl
lemma contrib_hExp_3_181 : contrib hExp (S6.mk 4 1 10 8 5 0) 3 = [] := by rfl
lemma contrib_hExp_3_182 : contrib hExp (S6.mk 4 1 12 2 7 2) 3 = [(S6.mk 2 0 3 1 6 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 1 6 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 1 7 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_183 : contrib hExp (S6.mk 4 1 14 2 3 4) 3 = [(S6.mk 2 0 5 1 2 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 5 1 2 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 2 1 3 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_184 : contrib hExp (S6.mk 4 1 16 2 5 0) 3 = [] := by rfl
lemma contrib_hExp_3_185 : contrib hExp (S6.mk 4 1 18 2 1 2) 3 = [(S6.mk 2 0 9 1 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 9 1 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 6 1 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_186 : contrib hExp (S6.mk 4 2 7 0 6 9) 3 = [] := by rfl
lemma contrib_hExp_3_187 : contrib hExp (S6.mk 4 2 7 0 12 3) 3 = [] := by rfl
lemma contrib_hExp_3_188 : contrib hExp (S6.mk 4 2 7 6 6 3) 3 = [(S6.mk 0 0 1 5 4 3, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_189 : contrib hExp (S6.mk 4 2 9 0 2 11) 3 = [] := by rfl
lemma contrib_hExp_3_190 : contrib hExp (S6.mk 4 2 9 0 8 5) 3 = [] := by rfl
lemma contrib_hExp_3_191 : contrib hExp (S6.mk 4 2 9 6 2 5) 3 = [(S6.mk 0 0 3 5 0 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 0 5 1 4, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 0 5 1 4, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_192 : contrib hExp (S6.mk 4 2 11 0 4 7) 3 = [] := by rfl
lemma contrib_hExp_3_193 : contrib hExp (S6.mk 4 2 11 0 10 1) 3 = [] := by rfl
lemma contrib_hExp_3_194 : contrib hExp (S6.mk 4 2 11 6 4 1) 3 = [(S6.mk 0 0 5 5 2 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 2 5 3 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 2 5 3 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_195 : contrib hExp (S6.mk 4 2 13 0 6 3) 3 = [] := by rfl
lemma contrib_hExp_3_196 : contrib hExp (S6.mk 4 2 15 0 2 5) 3 = [] := by rfl
lemma contrib_hExp_3_197 : contrib hExp (S6.mk 4 2 17 0 4 1) 3 = [] := by rfl
lemma contrib_hExp_3_198 : contrib hExp (S6.mk 4 3 6 4 3 8) 3 = [(S6.mk 0 1 0 3 1 8, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_199 : contrib hExp (S6.mk 4 3 6 4 9 2) 3 = [(S6.mk 0 1 0 3 7 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_200 : contrib hExp (S6.mk 4 3 6 10 3 2) 3 = [(S6.mk 0 1 0 9 1 2, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_201 : contrib hExp (S6.mk 4 3 8 4 5 4) 3 = [(S6.mk 0 1 2 3 3 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_202 : contrib hExp (S6.mk 4 3 10 4 7 0) 3 = [(S6.mk 0 1 4 3 5 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_203 : contrib hExp (S6.mk 4 3 12 4 3 2) 3 = [(S6.mk 0 1 6 3 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 3 3 2 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 3 3 2 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 3 0 3 3 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_204 : contrib hExp (S6.mk 4 4 7 2 2 9) 3 = [(S6.mk 0 2 1 1 0 9, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_205 : contrib hExp (S6.mk 4 4 7 2 8 3) 3 = [(S6.mk 0 2 1 1 6 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_206 : contrib hExp (S6.mk 4 4 7 8 2 3) 3 = [(S6.mk 0 2 1 7 0 3, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_207 : contrib hExp (S6.mk 4 4 9 2 4 5) 3 = [(S6.mk 0 2 3 1 2 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 0 1 3 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 0 1 3 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_208 : contrib hExp (S6.mk 4 4 11 2 6 1) 3 = [(S6.mk 0 2 5 1 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 2 1 5 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 2 1 5 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_209 : contrib hExp (S6.mk 4 4 13 2 2 3) 3 = [(S6.mk 0 2 7 1 0 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 4 1 1 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 4 1 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 4 1 1 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_210 : contrib hExp (S6.mk 4 5 6 0 5 8) 3 = [] := by rfl
lemma contrib_hExp_3_211 : contrib hExp (S6.mk 4 5 6 0 11 2) 3 = [] := by rfl
lemma contrib_hExp_3_212 : contrib hExp (S6.mk 4 5 6 6 5 2) 3 = [(S6.mk 0 3 0 5 3 2, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_213 : contrib hExp (S6.mk 4 5 8 0 1 10) 3 = [] := by rfl
lemma contrib_hExp_3_214 : contrib hExp (S6.mk 4 5 8 0 7 4) 3 = [] := by rfl
lemma contrib_hExp_3_215 : contrib hExp (S6.mk 4 5 8 6 1 4) 3 = [] := by rfl
lemma contrib_hExp_3_216 : contrib hExp (S6.mk 4 5 10 0 3 6) 3 = [] := by rfl
lemma contrib_hExp_3_217 : contrib hExp (S6.mk 4 5 10 0 9 0) 3 = [] := by rfl
lemma contrib_hExp_3_218 : contrib hExp (S6.mk 4 5 10 6 3 0) 3 = [(S6.mk 0 3 4 5 1 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_219 : contrib hExp (S6.mk 4 5 12 0 5 2) 3 = [] := by rfl
lemma contrib_hExp_3_220 : contrib hExp (S6.mk 4 5 14 0 1 4) 3 = [] := by rfl
lemma contrib_hExp_3_221 : contrib hExp (S6.mk 4 5 16 0 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_222 : contrib hExp (S6.mk 4 6 7 4 4 3) 3 = [(S6.mk 0 4 1 3 2 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_223 : contrib hExp (S6.mk 4 6 9 4 0 5) 3 = [] := by rfl
lemma contrib_hExp_3_224 : contrib hExp (S6.mk 4 6 11 4 2 1) 3 = [(S6.mk 0 4 5 3 0 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 2 3 1 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 2 3 1 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_225 : contrib hExp (S6.mk 4 7 6 2 1 8) 3 = [] := by rfl
lemma contrib_hExp_3_226 : contrib hExp (S6.mk 4 7 6 2 7 2) 3 = [(S6.mk 0 5 0 1 5 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_227 : contrib hExp (S6.mk 4 7 6 8 1 2) 3 = [] := by rfl
lemma contrib_hExp_3_228 : contrib hExp (S6.mk 4 7 8 2 3 4) 3 = [(S6.mk 0 5 2 1 1 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_229 : contrib hExp (S6.mk 4 7 10 2 5 0) 3 = [(S6.mk 0 5 4 1 3 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_230 : contrib hExp (S6.mk 4 7 12 2 1 2) 3 = [(S6.mk 2 6 3 1 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 6 3 1 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 0 1 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_231 : contrib hExp (S6.mk 4 8 7 0 6 3) 3 = [] := by rfl
lemma contrib_hExp_3_232 : contrib hExp (S6.mk 4 8 7 6 0 3) 3 = [] := by rfl
lemma contrib_hExp_3_233 : contrib hExp (S6.mk 4 8 9 0 2 5) 3 = [] := by rfl
lemma contrib_hExp_3_234 : contrib hExp (S6.mk 4 8 11 0 4 1) 3 = [] := by rfl
lemma contrib_hExp_3_235 : contrib hExp (S6.mk 4 8 13 0 0 3) 3 = [] := by rfl
lemma contrib_hExp_3_236 : contrib hExp (S6.mk 4 9 6 4 3 2) 3 = [(S6.mk 0 7 0 3 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_237 : contrib hExp (S6.mk 4 9 10 4 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_238 : contrib hExp (S6.mk 4 10 7 2 2 3) 3 = [(S6.mk 0 8 1 1 0 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_239 : contrib hExp (S6.mk 4 10 11 2 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_240 : contrib hExp (S6.mk 4 11 6 0 5 2) 3 = [] := by rfl
lemma contrib_hExp_3_241 : contrib hExp (S6.mk 4 11 8 0 1 4) 3 = [] := by rfl
lemma contrib_hExp_3_242 : contrib hExp (S6.mk 4 11 10 0 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_243 : contrib hExp (S6.mk 4 13 6 2 1 2) 3 = [] := by rfl
lemma contrib_hExp_3_244 : contrib hExp (S6.mk 4 14 7 0 0 3) 3 = [] := by rfl
lemma contrib_hExp_3_245 : contrib hExp (S6.mk 5 0 10 5 4 4) 3 = [(S6.mk 0 0 1 5 4 3, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 1 5 4 3, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_246 : contrib hExp (S6.mk 5 0 12 5 0 6) 3 = [(S6.mk 0 0 3 5 0 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 3 5 0 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 4 0 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_247 : contrib hExp (S6.mk 5 0 14 5 2 2) 3 = [(S6.mk 0 0 5 5 2 1, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 5 5 2 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 4 2 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_248 : contrib hExp (S6.mk 5 1 7 3 5 7) 3 = [] := by rfl
lemma contrib_hExp_3_249 : contrib hExp (S6.mk 5 1 7 3 11 1) 3 = [] := by rfl
lemma contrib_hExp_3_250 : contrib hExp (S6.mk 5 1 7 9 5 1) 3 = [] := by rfl
lemma contrib_hExp_3_251 : contrib hExp (S6.mk 5 1 9 3 1 9) 3 = [(S6.mk 0 1 0 3 1 8, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 2 0 8, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 3 1 8, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 2 0 8, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_252 : contrib hExp (S6.mk 5 1 9 3 7 3) 3 = [(S6.mk 0 1 0 3 7 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 2 6 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 3 7 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 2 6 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_253 : contrib hExp (S6.mk 5 1 9 9 1 3) 3 = [(S6.mk 0 1 0 9 1 2, 9, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 8 0 2, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 9 1 2, 9, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 8 0 2, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_254 : contrib hExp (S6.mk 5 1 11 3 3 5) 3 = [(S6.mk 0 1 2 3 3 4, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 2 2 2 4, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 2 3 3 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 2 2 2 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_255 : contrib hExp (S6.mk 5 1 13 3 5 1) 3 = [(S6.mk 0 1 4 3 5 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 4 2 4 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 4 3 5 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 4 2 4 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_256 : contrib hExp (S6.mk 5 1 15 3 1 3) 3 = [(S6.mk 0 1 6 3 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 6 2 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 6 3 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 6 2 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 2 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_257 : contrib hExp (S6.mk 5 2 6 7 2 6) 3 = [(S6.mk 1 0 0 6 0 6, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_258 : contrib hExp (S6.mk 5 2 6 13 2 0) 3 = [(S6.mk 1 0 0 12 0 0, 12, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_259 : contrib hExp (S6.mk 5 2 8 1 4 8) 3 = [] := by rfl
lemma contrib_hExp_3_260 : contrib hExp (S6.mk 5 2 8 1 10 2) 3 = [] := by rfl
lemma contrib_hExp_3_261 : contrib hExp (S6.mk 5 2 8 7 4 2) 3 = [(S6.mk 1 0 2 6 2 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_262 : contrib hExp (S6.mk 5 2 10 1 0 10) 3 = [(S6.mk 0 2 1 1 0 9, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 1 1 0 9, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_263 : contrib hExp (S6.mk 5 2 10 1 6 4) 3 = [(S6.mk 0 2 1 1 6 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 1 1 6 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_264 : contrib hExp (S6.mk 5 2 10 7 0 4) 3 = [(S6.mk 0 2 1 7 0 3, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 1 7 0 3, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_265 : contrib hExp (S6.mk 5 2 12 1 2 6) 3 = [(S6.mk 0 2 3 1 2 5, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 3 1 2 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_266 : contrib hExp (S6.mk 5 2 12 7 2 0) 3 = [(S6.mk 1 0 6 6 0 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_267 : contrib hExp (S6.mk 5 2 14 1 4 2) 3 = [(S6.mk 0 2 5 1 4 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 5 1 4 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_268 : contrib hExp (S6.mk 5 2 16 1 0 4) 3 = [(S6.mk 0 2 7 1 0 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 7 1 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_269 : contrib hExp (S6.mk 5 3 7 5 1 7) 3 = [] := by rfl
lemma contrib_hExp_3_270 : contrib hExp (S6.mk 5 3 7 5 7 1) 3 = [(S6.mk 1 1 1 4 5 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_271 : contrib hExp (S6.mk 5 3 7 11 1 1) 3 = [] := by rfl
lemma contrib_hExp_3_272 : contrib hExp (S6.mk 5 3 9 5 3 3) 3 = [(S6.mk 0 3 0 5 3 2, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 3 4 1 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 0 4 2 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 0 5 3 2, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 0 4 2 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_273 : contrib hExp (S6.mk 5 3 13 5 1 1) 3 = [(S6.mk 0 3 4 5 1 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 4 4 0 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 4 5 1 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 4 4 0 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_274 : contrib hExp (S6.mk 5 4 6 3 4 6) 3 = [(S6.mk 1 2 0 2 2 6, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_275 : contrib hExp (S6.mk 5 4 6 3 10 0) 3 = [(S6.mk 1 2 0 2 8 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_276 : contrib hExp (S6.mk 5 4 6 9 4 0) 3 = [(S6.mk 1 2 0 8 2 0, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_277 : contrib hExp (S6.mk 5 4 8 3 6 2) 3 = [(S6.mk 1 2 2 2 4 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_278 : contrib hExp (S6.mk 5 4 10 3 2 4) 3 = [(S6.mk 0 4 1 3 2 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 4 2 0 4, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 1 2 1 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 1 3 2 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 1 2 1 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_279 : contrib hExp (S6.mk 5 4 12 3 4 0) 3 = [(S6.mk 1 2 6 2 2 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_280 : contrib hExp (S6.mk 5 4 14 3 0 2) 3 = [(S6.mk 0 4 5 3 0 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 5 3 0 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 2 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_281 : contrib hExp (S6.mk 5 5 7 1 3 7) 3 = [] := by rfl
lemma contrib_hExp_3_282 : contrib hExp (S6.mk 5 5 7 1 9 1) 3 = [] := by rfl
lemma contrib_hExp_3_283 : contrib hExp (S6.mk 5 5 7 7 3 1) 3 = [(S6.mk 1 3 1 6 1 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_284 : contrib hExp (S6.mk 5 5 9 1 5 3) 3 = [(S6.mk 0 5 0 1 5 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 0 1 5 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_285 : contrib hExp (S6.mk 5 5 11 1 1 5) 3 = [(S6.mk 0 5 2 1 1 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 2 1 1 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_286 : contrib hExp (S6.mk 5 5 13 1 3 1) 3 = [(S6.mk 0 5 4 1 3 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 4 1 3 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_287 : contrib hExp (S6.mk 5 6 6 5 0 6) 3 = [] := by rfl
lemma contrib_hExp_3_288 : contrib hExp (S6.mk 5 6 6 5 6 0) 3 = [(S6.mk 1 4 0 4 4 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_289 : contrib hExp (S6.mk 5 6 8 5 2 2) 3 = [(S6.mk 1 4 2 4 0 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_290 : contrib hExp (S6.mk 5 6 12 5 0 0) 3 = [] := by rfl
lemma contrib_hExp_3_291 : contrib hExp (S6.mk 5 7 7 3 5 1) 3 = [(S6.mk 1 5 1 2 3 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_292 : contrib hExp (S6.mk 5 7 9 3 1 3) 3 = [(S6.mk 0 7 0 3 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 6 0 2 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 7 0 3 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 6 0 2 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_293 : contrib hExp (S6.mk 5 8 6 1 2 6) 3 = [] := by rfl
lemma contrib_hExp_3_294 : contrib hExp (S6.mk 5 8 6 1 8 0) 3 = [] := by rfl
lemma contrib_hExp_3_295 : contrib hExp (S6.mk 5 8 6 7 2 0) 3 = [(S6.mk 1 6 0 6 0 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_296 : contrib hExp (S6.mk 5 8 8 1 4 2) 3 = [] := by rfl
lemma contrib_hExp_3_297 : contrib hExp (S6.mk 5 8 12 1 2 0) 3 = [] := by rfl
lemma contrib_hExp_3_298 : contrib hExp (S6.mk 5 9 7 5 1 1) 3 = [] := by rfl
lemma contrib_hExp_3_299 : contrib hExp (S6.mk 5 10 6 3 4 0) 3 = [(S6.mk 1 8 0 2 2 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_300 : contrib hExp (S6.mk 5 10 8 3 0 2) 3 = [] := by rfl
lemma contrib_hExp_3_301 : contrib hExp (S6.mk 5 11 7 1 3 1) 3 = [] := by rfl
lemma contrib_hExp_3_302 : contrib hExp (S6.mk 5 14 6 1 2 0) 3 = [] := by rfl
lemma contrib_hExp_3_303 : contrib hExp (S6.mk 6 0 7 0 4 11) 3 = [] := by rfl
lemma contrib_hExp_3_304 : contrib hExp (S6.mk 6 0 7 0 10 5) 3 = [] := by rfl
lemma contrib_hExp_3_305 : contrib hExp (S6.mk 6 0 7 6 4 5) 3 = [] := by rfl
lemma contrib_hExp_3_306 : contrib hExp (S6.mk 6 0 9 0 0 13) 3 = [] := by rfl
lemma contrib_hExp_3_307 : contrib hExp (S6.mk 6 0 9 0 6 7) 3 = [] := by rfl
lemma contrib_hExp_3_308 : contrib hExp (S6.mk 6 0 9 0 12 1) 3 = [] := by rfl
lemma contrib_hExp_3_309 : contrib hExp (S6.mk 6 0 9 6 0 7) 3 = [(S6.mk 1 0 0 6 0 6, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 6 0 6, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_310 : contrib hExp (S6.mk 6 0 9 6 6 1) 3 = [(S6.mk 1 0 0 6 6 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 6 6 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_311 : contrib hExp (S6.mk 6 0 9 12 0 1) 3 = [(S6.mk 1 0 0 12 0 0, 12, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 12 0 0, 12, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_312 : contrib hExp (S6.mk 6 0 11 0 2 9) 3 = [] := by rfl
lemma contrib_hExp_3_313 : contrib hExp (S6.mk 6 0 11 0 8 3) 3 = [] := by rfl
lemma contrib_hExp_3_314 : contrib hExp (S6.mk 6 0 11 6 2 3) 3 = [(S6.mk 1 0 2 6 2 2, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 2 6 2 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_315 : contrib hExp (S6.mk 6 0 13 0 4 5) 3 = [] := by rfl
lemma contrib_hExp_3_316 : contrib hExp (S6.mk 6 0 15 0 0 7) 3 = [] := by rfl
lemma contrib_hExp_3_317 : contrib hExp (S6.mk 6 0 15 0 6 1) 3 = [] := by rfl
lemma contrib_hExp_3_318 : contrib hExp (S6.mk 6 0 15 6 0 1) 3 = [(S6.mk 1 0 6 6 0 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 6 6 0 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_319 : contrib hExp (S6.mk 6 0 17 0 2 3) 3 = [] := by rfl
lemma contrib_hExp_3_320 : contrib hExp (S6.mk 6 0 21 0 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_321 : contrib hExp (S6.mk 6 1 6 4 7 4) 3 = [] := by rfl
lemma contrib_hExp_3_322 : contrib hExp (S6.mk 6 1 8 4 3 6) 3 = [] := by rfl
lemma contrib_hExp_3_323 : contrib hExp (S6.mk 6 1 8 4 9 0) 3 = [] := by rfl
lemma contrib_hExp_3_324 : contrib hExp (S6.mk 6 1 8 10 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_325 : contrib hExp (S6.mk 6 1 10 4 5 2) 3 = [(S6.mk 1 1 1 4 5 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 1 3 4 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 1 4 5 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 1 3 4 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_326 : contrib hExp (S6.mk 6 1 12 4 1 4) 3 = [(S6.mk 1 1 3 4 1 3, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 3 3 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 3 4 1 3, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 3 3 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 0 3 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_327 : contrib hExp (S6.mk 6 1 14 4 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_328 : contrib hExp (S6.mk 6 2 9 2 2 7) 3 = [(S6.mk 1 2 0 2 2 6, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 1 0 7, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 1 1 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 0 2 2 6, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 1 1 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_329 : contrib hExp (S6.mk 6 2 9 2 8 1) 3 = [(S6.mk 1 2 0 2 8 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 1 6 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 1 7 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 0 2 8 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 1 7 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_330 : contrib hExp (S6.mk 6 2 9 8 2 1) 3 = [(S6.mk 1 2 0 8 2 0, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 7 0 1, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 7 1 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 0 8 2 0, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 7 1 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_331 : contrib hExp (S6.mk 6 2 15 2 2 1) 3 = [(S6.mk 1 2 6 2 2 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 9 1 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 6 1 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 6 2 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 6 1 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_332 : contrib hExp (S6.mk 6 3 10 0 1 8) 3 = [] := by rfl
lemma contrib_hExp_3_333 : contrib hExp (S6.mk 6 3 10 6 1 2) 3 = [(S6.mk 1 3 1 6 1 1, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 1 5 0 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 1 6 1 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 1 5 0 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_334 : contrib hExp (S6.mk 6 3 16 0 1 2) 3 = [] := by rfl
lemma contrib_hExp_3_335 : contrib hExp (S6.mk 6 4 11 4 0 3) 3 = [(S6.mk 1 4 2 4 0 2, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 4 2 4 0 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_336 : contrib hExp (S6.mk 6 5 8 2 1 6) 3 = [] := by rfl
lemma contrib_hExp_3_337 : contrib hExp (S6.mk 6 5 8 8 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_338 : contrib hExp (S6.mk 6 5 14 2 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_339 : contrib hExp (S6.mk 6 6 9 0 0 7) 3 = [] := by rfl
lemma contrib_hExp_3_340 : contrib hExp (S6.mk 6 6 9 6 0 1) 3 = [(S6.mk 1 6 0 6 0 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 6 0 6 0 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_341 : contrib hExp (S6.mk 6 8 9 2 2 1) 3 = [(S6.mk 1 8 0 2 2 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 6 3 1 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 0 1 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 8 0 2 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 0 1 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_342 : contrib hExp (S6.mk 7 0 6 1 6 8) 3 = [] := by rfl
lemma contrib_hExp_3_343 : contrib hExp (S6.mk 7 0 6 1 12 2) 3 = [] := by rfl
lemma contrib_hExp_3_344 : contrib hExp (S6.mk 7 0 6 7 6 2) 3 = [] := by rfl
lemma contrib_hExp_3_345 : contrib hExp (S6.mk 7 0 8 1 2 10) 3 = [] := by rfl
lemma contrib_hExp_3_346 : contrib hExp (S6.mk 7 0 8 1 8 4) 3 = [] := by rfl
lemma contrib_hExp_3_347 : contrib hExp (S6.mk 7 0 8 7 2 4) 3 = [] := by rfl
lemma contrib_hExp_3_348 : contrib hExp (S6.mk 7 0 10 1 4 6) 3 = [(S6.mk 2 0 1 1 4 5, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 1 1 4 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_349 : contrib hExp (S6.mk 7 0 10 1 10 0) 3 = [] := by rfl
lemma contrib_hExp_3_350 : contrib hExp (S6.mk 7 0 10 7 4 0) 3 = [] := by rfl
lemma contrib_hExp_3_351 : contrib hExp (S6.mk 7 0 12 1 0 8) 3 = [(S6.mk 2 0 3 1 0 7, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 1 0 7, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_352 : contrib hExp (S6.mk 7 0 12 1 6 2) 3 = [(S6.mk 2 0 3 1 6 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 1 6 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_353 : contrib hExp (S6.mk 7 0 12 7 0 2) 3 = [(S6.mk 2 0 3 7 0 1, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 7 0 1, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 0 6 0 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_354 : contrib hExp (S6.mk 7 0 14 1 2 4) 3 = [(S6.mk 2 0 5 1 2 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 5 1 2 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_355 : contrib hExp (S6.mk 7 0 16 1 4 0) 3 = [] := by rfl
lemma contrib_hExp_3_356 : contrib hExp (S6.mk 7 1 9 5 1 5) 3 = [(S6.mk 0 0 3 5 0 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 0 5 1 4, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 3 5 0 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 4 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 0 5 1 4, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 4 0 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_357 : contrib hExp (S6.mk 7 1 11 5 3 1) 3 = [(S6.mk 0 0 5 5 2 1, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 2 5 3 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 5 5 2 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 4 2 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 2 5 3 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 4 2 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_358 : contrib hExp (S6.mk 7 2 6 3 2 8) 3 = [(S6.mk 0 1 0 3 1 8, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 3 1 8, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 2 0 8, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_359 : contrib hExp (S6.mk 7 2 6 3 8 2) 3 = [(S6.mk 0 1 0 3 7 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 3 7 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 2 6 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_360 : contrib hExp (S6.mk 7 2 6 9 2 2) 3 = [(S6.mk 0 1 0 9 1 2, 9, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 9 1 2, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 8 0 2, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_361 : contrib hExp (S6.mk 7 2 8 3 4 4) 3 = [(S6.mk 0 1 2 3 3 4, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 2 3 3 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 2 2 2 4, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_362 : contrib hExp (S6.mk 7 2 10 3 6 0) 3 = [(S6.mk 0 1 4 3 5 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 4 3 5 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 4 2 4 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_363 : contrib hExp (S6.mk 7 2 12 3 2 2) 3 = [(S6.mk 0 1 6 3 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 3 3 2 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 6 3 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 6 2 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 2 1 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 3 3 2 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 2 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 0 2 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_364 : contrib hExp (S6.mk 7 3 7 1 1 9) 3 = [(S6.mk 0 2 1 1 0 9, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 1 1 0 9, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_365 : contrib hExp (S6.mk 7 3 9 1 3 5) 3 = [(S6.mk 0 2 3 1 2 5, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 0 1 3 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 3 1 2 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 0 1 3 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_366 : contrib hExp (S6.mk 7 3 11 1 5 1) 3 = [(S6.mk 0 2 5 1 4 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 2 1 5 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 5 1 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 2 1 5 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_367 : contrib hExp (S6.mk 7 3 13 1 1 3) 3 = [(S6.mk 0 2 7 1 0 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 4 1 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 7 1 0 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 4 1 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_368 : contrib hExp (S6.mk 7 4 6 5 4 2) 3 = [(S6.mk 0 3 0 5 3 2, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 0 5 3 2, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 0 4 2 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_369 : contrib hExp (S6.mk 7 4 10 5 2 0) 3 = [(S6.mk 0 3 4 5 1 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 4 5 1 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 4 4 0 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_370 : contrib hExp (S6.mk 7 5 11 3 1 1) 3 = [(S6.mk 0 4 5 3 0 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 2 3 1 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 5 3 0 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 2 0 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 2 3 1 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 2 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_371 : contrib hExp (S6.mk 7 6 6 1 6 2) 3 = [(S6.mk 0 5 0 1 5 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 0 1 5 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_372 : contrib hExp (S6.mk 7 6 8 1 2 4) 3 = [(S6.mk 0 5 2 1 1 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 2 1 1 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_373 : contrib hExp (S6.mk 8 0 7 2 4 7) 3 = [] := by rfl
lemma contrib_hExp_3_374 : contrib hExp (S6.mk 8 0 7 2 10 1) 3 = [] := by rfl
lemma contrib_hExp_3_375 : contrib hExp (S6.mk 8 0 7 8 4 1) 3 = [] := by rfl
lemma contrib_hExp_3_376 : contrib hExp (S6.mk 8 1 6 6 1 6) 3 = [(S6.mk 1 0 0 6 0 6, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 6 0 6, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_377 : contrib hExp (S6.mk 8 1 6 6 7 0) 3 = [(S6.mk 1 0 0 6 6 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 6 6 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_378 : contrib hExp (S6.mk 8 1 6 12 1 0) 3 = [(S6.mk 1 0 0 12 0 0, 12, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 12 0 0, 12, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_379 : contrib hExp (S6.mk 8 1 8 6 3 2) 3 = [(S6.mk 1 0 2 6 2 2, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 2 6 2 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_380 : contrib hExp (S6.mk 8 1 12 6 1 0) 3 = [(S6.mk 1 0 6 6 0 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 6 6 0 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_381 : contrib hExp (S6.mk 8 3 6 2 3 6) 3 = [(S6.mk 1 2 0 2 2 6, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 0 2 2 6, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 1 1 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_382 : contrib hExp (S6.mk 8 3 6 2 9 0) 3 = [(S6.mk 1 2 0 2 8 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 0 2 8 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 1 7 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_383 : contrib hExp (S6.mk 8 3 6 8 3 0) 3 = [(S6.mk 1 2 0 8 2 0, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 0 8 2 0, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 7 1 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_384 : contrib hExp (S6.mk 8 5 6 4 5 0) 3 = [(S6.mk 1 4 0 4 4 0, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 4 0 4 4 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 3 0 3 3 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_385 : contrib hExp (S6.mk 8 5 8 4 1 2) 3 = [(S6.mk 1 4 2 4 0 2, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 4 2 4 0 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_386 : contrib hExp (S6.mk 10 0 7 4 4 3) 3 = [(S6.mk 0 0 1 5 4 3, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_387 : contrib hExp (S6.mk 10 0 9 4 0 5) 3 = [(S6.mk 0 0 3 5 0 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 4 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 4 0 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_388 : contrib hExp (S6.mk 10 0 11 4 2 1) 3 = [(S6.mk 0 0 5 5 2 1, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 4 2 0, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 4 2 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_389 : contrib hExp (S6.mk 10 1 6 2 1 8) 3 = [(S6.mk 0 1 0 3 1 8, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 2 0 8, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 2 0 8, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_390 : contrib hExp (S6.mk 10 1 6 2 7 2) 3 = [(S6.mk 0 1 0 3 7 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 2 6 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 2 6 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_391 : contrib hExp (S6.mk 10 1 6 8 1 2) 3 = [(S6.mk 0 1 0 9 1 2, 9, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 8 0 2, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 8 0 2, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_392 : contrib hExp (S6.mk 10 1 8 2 3 4) 3 = [(S6.mk 0 1 2 3 3 4, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 2 2 2 4, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 2 2 2 4, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_393 : contrib hExp (S6.mk 10 1 10 2 5 0) 3 = [(S6.mk 0 1 4 3 5 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 4 2 4 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 4 2 4 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_394 : contrib hExp (S6.mk 10 1 12 2 1 2) 3 = [(S6.mk 0 1 6 3 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 6 2 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 2 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 6 2 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 1 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 2 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 1 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 1 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_395 : contrib hExp (S6.mk 10 2 7 0 0 9) 3 = [(S6.mk 0 2 1 1 0 9, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_396 : contrib hExp (S6.mk 10 2 7 0 6 3) 3 = [(S6.mk 0 2 1 1 6 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_397 : contrib hExp (S6.mk 10 2 7 6 0 3) 3 = [(S6.mk 0 2 1 7 0 3, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_398 : contrib hExp (S6.mk 10 2 9 0 2 5) 3 = [(S6.mk 0 2 3 1 2 5, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_399 : contrib hExp (S6.mk 10 2 11 0 4 1) 3 = [(S6.mk 0 2 5 1 4 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_400 : contrib hExp (S6.mk 10 3 6 4 3 2) 3 = [(S6.mk 0 3 0 5 3 2, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 0 4 2 2, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 0 4 2 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 0 3 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_401 : contrib hExp (S6.mk 10 3 10 4 1 0) 3 = [(S6.mk 0 3 4 5 1 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 4 4 0 0, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 4 4 0 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_402 : contrib hExp (S6.mk 10 4 7 2 2 3) 3 = [(S6.mk 0 4 1 3 2 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 1 2 1 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 1 2 1 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 1 1 0 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_403 : contrib hExp (S6.mk 10 4 11 2 0 1) 3 = [(S6.mk 0 4 5 3 0 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 2 0 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 2 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_404 : contrib hExp (S6.mk 10 5 6 0 5 2) 3 = [(S6.mk 0 5 0 1 5 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_405 : contrib hExp (S6.mk 10 5 8 0 1 4) 3 = [(S6.mk 0 5 2 1 1 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_406 : contrib hExp (S6.mk 10 5 10 0 3 0) 3 = [(S6.mk 0 5 4 1 3 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_407 : contrib hExp (S6.mk 10 7 6 2 1 2) 3 = [(S6.mk 0 7 0 3 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 6 0 2 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 6 0 2 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_408 : contrib hExp (S6.mk 10 8 7 0 0 3) 3 = [(S6.mk 0 8 1 1 0 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_409 : contrib hExp (S6.mk 11 0 6 5 0 6) 3 = [(S6.mk 1 0 0 6 0 6, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_410 : contrib hExp (S6.mk 11 0 6 5 6 0) 3 = [(S6.mk 1 0 0 6 6 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_411 : contrib hExp (S6.mk 11 0 6 11 0 0) 3 = [(S6.mk 1 0 0 12 0 0, 12, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_412 : contrib hExp (S6.mk 11 1 7 3 5 1) 3 = [(S6.mk 1 1 1 4 5 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 1 3 4 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 1 3 4 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_413 : contrib hExp (S6.mk 11 1 9 3 1 3) 3 = [(S6.mk 1 1 3 4 1 3, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 3 3 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 0 3 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 3 3 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 2 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 0 3 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 2 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_414 : contrib hExp (S6.mk 11 2 6 1 2 6) 3 = [(S6.mk 1 2 0 2 2 6, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 1 1 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 1 1 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_415 : contrib hExp (S6.mk 11 2 6 1 8 0) 3 = [(S6.mk 1 2 0 2 8 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 1 7 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 1 7 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_416 : contrib hExp (S6.mk 11 2 6 7 2 0) 3 = [(S6.mk 1 2 0 8 2 0, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 7 1 0, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 7 1 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 0 6 0 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_417 : contrib hExp (S6.mk 11 2 8 1 4 2) 3 = [(S6.mk 1 2 2 2 4 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 2 1 3 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 2 1 3 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_418 : contrib hExp (S6.mk 11 2 10 1 0 4) 3 = [(S6.mk 1 2 4 2 0 4, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 1 1 0 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 1 1 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_419 : contrib hExp (S6.mk 11 2 12 1 2 0) 3 = [(S6.mk 1 2 6 2 2 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 6 1 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 6 1 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_420 : contrib hExp (S6.mk 11 3 7 5 1 1) 3 = [(S6.mk 1 3 1 6 1 1, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 1 5 0 1, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 1 5 0 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_421 : contrib hExp (S6.mk 11 4 8 3 0 2) 3 = [(S6.mk 1 4 2 4 0 2, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_422 : contrib hExp (S6.mk 11 5 7 1 3 1) 3 = [(S6.mk 1 5 1 2 3 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 4 1 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 4 1 1 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_423 : contrib hExp (S6.mk 11 6 6 5 0 0) 3 = [(S6.mk 1 6 0 6 0 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_424 : contrib hExp (S6.mk 11 8 6 1 2 0) 3 = [(S6.mk 1 8 0 2 2 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 0 1 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 0 1 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_425 : contrib hExp (S6.mk 12 0 1 0 4 11) 3 = [] := by rfl
lemma contrib_hExp_3_426 : contrib hExp (S6.mk 12 0 1 0 10 5) 3 = [] := by rfl
lemma contrib_hExp_3_427 : contrib hExp (S6.mk 12 0 1 6 4 5) 3 = [] := by rfl
lemma contrib_hExp_3_428 : contrib hExp (S6.mk 12 0 3 0 0 13) 3 = [] := by rfl
lemma contrib_hExp_3_429 : contrib hExp (S6.mk 12 0 3 0 6 7) 3 = [] := by rfl
lemma contrib_hExp_3_430 : contrib hExp (S6.mk 12 0 3 0 12 1) 3 = [] := by rfl
lemma contrib_hExp_3_431 : contrib hExp (S6.mk 12 0 3 6 0 7) 3 = [] := by rfl
lemma contrib_hExp_3_432 : contrib hExp (S6.mk 12 0 3 6 6 1) 3 = [] := by rfl
lemma contrib_hExp_3_433 : contrib hExp (S6.mk 12 0 3 12 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_434 : contrib hExp (S6.mk 12 0 5 0 2 9) 3 = [] := by rfl
lemma contrib_hExp_3_435 : contrib hExp (S6.mk 12 0 5 0 8 3) 3 = [] := by rfl
lemma contrib_hExp_3_436 : contrib hExp (S6.mk 12 0 5 6 2 3) 3 = [] := by rfl
lemma contrib_hExp_3_437 : contrib hExp (S6.mk 12 0 7 0 4 5) 3 = [(S6.mk 2 0 1 1 4 5, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_438 : contrib hExp (S6.mk 12 0 9 0 0 7) 3 = [(S6.mk 2 0 3 1 0 7, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_439 : contrib hExp (S6.mk 12 0 9 0 6 1) 3 = [(S6.mk 2 0 3 1 6 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_440 : contrib hExp (S6.mk 12 0 9 6 0 1) 3 = [(S6.mk 2 0 3 7 0 1, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 0 6 0 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 0 6 0 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_441 : contrib hExp (S6.mk 12 0 11 0 2 3) 3 = [(S6.mk 2 0 5 1 2 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_442 : contrib hExp (S6.mk 12 0 15 0 0 1) 3 = [(S6.mk 2 0 9 1 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_443 : contrib hExp (S6.mk 12 1 0 4 1 10) 3 = [] := by rfl
lemma contrib_hExp_3_444 : contrib hExp (S6.mk 12 1 0 4 7 4) 3 = [] := by rfl
lemma contrib_hExp_3_445 : contrib hExp (S6.mk 12 1 2 4 3 6) 3 = [] := by rfl
lemma contrib_hExp_3_446 : contrib hExp (S6.mk 12 1 2 4 9 0) 3 = [] := by rfl
lemma contrib_hExp_3_447 : contrib hExp (S6.mk 12 1 2 10 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_448 : contrib hExp (S6.mk 12 1 4 4 5 2) 3 = [] := by rfl
lemma contrib_hExp_3_449 : contrib hExp (S6.mk 12 1 6 4 1 4) 3 = [(S6.mk 2 1 0 5 1 4, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 4 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 4 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_450 : contrib hExp (S6.mk 12 1 8 4 3 0) 3 = [(S6.mk 2 1 2 5 3 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 4 2 0, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 4 2 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_451 : contrib hExp (S6.mk 12 2 1 2 0 11) 3 = [] := by rfl
lemma contrib_hExp_3_452 : contrib hExp (S6.mk 12 2 3 2 2 7) 3 = [] := by rfl
lemma contrib_hExp_3_453 : contrib hExp (S6.mk 12 2 3 2 8 1) 3 = [] := by rfl
lemma contrib_hExp_3_454 : contrib hExp (S6.mk 12 2 3 8 2 1) 3 = [] := by rfl
lemma contrib_hExp_3_455 : contrib hExp (S6.mk 12 2 5 2 4 3) 3 = [] := by rfl
lemma contrib_hExp_3_456 : contrib hExp (S6.mk 12 2 9 2 2 1) 3 = [(S6.mk 2 2 3 3 2 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 2 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 0 2 2 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 2 1 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 1 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 1 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 0 2 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 1 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_457 : contrib hExp (S6.mk 12 3 0 0 3 10) 3 = [] := by rfl
lemma contrib_hExp_3_458 : contrib hExp (S6.mk 12 3 0 0 9 4) 3 = [] := by rfl
lemma contrib_hExp_3_459 : contrib hExp (S6.mk 12 3 0 6 3 4) 3 = [] := by rfl
lemma contrib_hExp_3_460 : contrib hExp (S6.mk 12 3 2 0 5 6) 3 = [] := by rfl
lemma contrib_hExp_3_461 : contrib hExp (S6.mk 12 3 2 0 11 0) 3 = [] := by rfl
lemma contrib_hExp_3_462 : contrib hExp (S6.mk 12 3 2 6 5 0) 3 = [] := by rfl
lemma contrib_hExp_3_463 : contrib hExp (S6.mk 12 3 4 0 1 8) 3 = [] := by rfl
lemma contrib_hExp_3_464 : contrib hExp (S6.mk 12 3 4 0 7 2) 3 = [] := by rfl
lemma contrib_hExp_3_465 : contrib hExp (S6.mk 12 3 4 6 1 2) 3 = [] := by rfl
lemma contrib_hExp_3_466 : contrib hExp (S6.mk 12 3 6 0 3 4) 3 = [(S6.mk 2 3 0 1 3 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_467 : contrib hExp (S6.mk 12 3 8 0 5 0) 3 = [(S6.mk 2 3 2 1 5 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_468 : contrib hExp (S6.mk 12 3 10 0 1 2) 3 = [(S6.mk 2 3 4 1 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_469 : contrib hExp (S6.mk 12 4 1 4 2 5) 3 = [] := by rfl
lemma contrib_hExp_3_470 : contrib hExp (S6.mk 12 4 3 4 4 1) 3 = [] := by rfl
lemma contrib_hExp_3_471 : contrib hExp (S6.mk 12 4 5 4 0 3) 3 = [] := by rfl
lemma contrib_hExp_3_472 : contrib hExp (S6.mk 12 5 0 2 5 4) 3 = [] := by rfl
lemma contrib_hExp_3_473 : contrib hExp (S6.mk 12 5 2 2 1 6) 3 = [] := by rfl
lemma contrib_hExp_3_474 : contrib hExp (S6.mk 12 5 2 2 7 0) 3 = [] := by rfl
lemma contrib_hExp_3_475 : contrib hExp (S6.mk 12 5 2 8 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_476 : contrib hExp (S6.mk 12 5 4 2 3 2) 3 = [] := by rfl
lemma contrib_hExp_3_477 : contrib hExp (S6.mk 12 5 8 2 1 0) 3 = [(S6.mk 2 5 2 3 1 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 2 0 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 2 0 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_478 : contrib hExp (S6.mk 12 6 1 0 4 5) 3 = [] := by rfl
lemma contrib_hExp_3_479 : contrib hExp (S6.mk 12 6 3 0 0 7) 3 = [] := by rfl
lemma contrib_hExp_3_480 : contrib hExp (S6.mk 12 6 3 0 6 1) 3 = [] := by rfl
lemma contrib_hExp_3_481 : contrib hExp (S6.mk 12 6 3 6 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_482 : contrib hExp (S6.mk 12 6 5 0 2 3) 3 = [] := by rfl
lemma contrib_hExp_3_483 : contrib hExp (S6.mk 12 6 9 0 0 1) 3 = [(S6.mk 2 6 3 1 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_484 : contrib hExp (S6.mk 12 7 0 4 1 4) 3 = [] := by rfl
lemma contrib_hExp_3_485 : contrib hExp (S6.mk 12 7 2 4 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_486 : contrib hExp (S6.mk 12 8 1 2 0 5) 3 = [] := by rfl
lemma contrib_hExp_3_487 : contrib hExp (S6.mk 12 8 3 2 2 1) 3 = [] := by rfl
lemma contrib_hExp_3_488 : contrib hExp (S6.mk 12 9 0 0 3 4) 3 = [] := by rfl
lemma contrib_hExp_3_489 : contrib hExp (S6.mk 12 9 2 0 5 0) 3 = [] := by rfl
lemma contrib_hExp_3_490 : contrib hExp (S6.mk 12 9 4 0 1 2) 3 = [] := by rfl
lemma contrib_hExp_3_491 : contrib hExp (S6.mk 12 11 2 2 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_492 : contrib hExp (S6.mk 12 12 3 0 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_493 : contrib hExp (S6.mk 13 0 0 1 6 8) 3 = [] := by rfl
lemma contrib_hExp_3_494 : contrib hExp (S6.mk 13 0 0 1 12 2) 3 = [] := by rfl
lemma contrib_hExp_3_495 : contrib hExp (S6.mk 13 0 0 7 0 8) 3 = [] := by rfl
lemma contrib_hExp_3_496 : contrib hExp (S6.mk 13 0 0 7 6 2) 3 = [] := by rfl
lemma contrib_hExp_3_497 : contrib hExp (S6.mk 13 0 2 1 2 10) 3 = [] := by rfl
lemma contrib_hExp_3_498 : contrib hExp (S6.mk 13 0 2 1 8 4) 3 = [] := by rfl
lemma contrib_hExp_3_499 : contrib hExp (S6.mk 13 0 2 7 2 4) 3 = [] := by rfl
lemma contrib_hExp_3_500 : contrib hExp (S6.mk 13 0 4 1 4 6) 3 = [] := by rfl
lemma contrib_hExp_3_501 : contrib hExp (S6.mk 13 0 4 1 10 0) 3 = [] := by rfl
lemma contrib_hExp_3_502 : contrib hExp (S6.mk 13 0 4 7 4 0) 3 = [] := by rfl
lemma contrib_hExp_3_503 : contrib hExp (S6.mk 13 0 6 1 0 8) 3 = [(S6.mk 3 0 0 2 0 8, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_504 : contrib hExp (S6.mk 13 0 6 1 6 2) 3 = [(S6.mk 3 0 0 2 6 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_505 : contrib hExp (S6.mk 13 0 6 7 0 2) 3 = [(S6.mk 3 0 0 8 0 2, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_506 : contrib hExp (S6.mk 13 0 8 1 2 4) 3 = [(S6.mk 3 0 2 2 2 4, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_507 : contrib hExp (S6.mk 13 0 10 1 4 0) 3 = [(S6.mk 3 0 4 2 4 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_508 : contrib hExp (S6.mk 13 0 12 1 0 2) 3 = [(S6.mk 3 0 6 2 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 1 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 1 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_509 : contrib hExp (S6.mk 13 1 1 5 5 3) 3 = [] := by rfl
lemma contrib_hExp_3_510 : contrib hExp (S6.mk 13 1 3 5 1 5) 3 = [] := by rfl
lemma contrib_hExp_3_511 : contrib hExp (S6.mk 13 1 5 5 3 1) 3 = [] := by rfl
lemma contrib_hExp_3_512 : contrib hExp (S6.mk 13 2 0 3 2 8) 3 = [] := by rfl
lemma contrib_hExp_3_513 : contrib hExp (S6.mk 13 2 0 3 8 2) 3 = [] := by rfl
lemma contrib_hExp_3_514 : contrib hExp (S6.mk 13 2 0 9 2 2) 3 = [] := by rfl
lemma contrib_hExp_3_515 : contrib hExp (S6.mk 13 2 2 3 4 4) 3 = [] := by rfl
lemma contrib_hExp_3_516 : contrib hExp (S6.mk 13 2 4 3 0 6) 3 = [] := by rfl
lemma contrib_hExp_3_517 : contrib hExp (S6.mk 13 2 4 3 6 0) 3 = [] := by rfl
lemma contrib_hExp_3_518 : contrib hExp (S6.mk 13 2 4 9 0 0) 3 = [] := by rfl
lemma contrib_hExp_3_519 : contrib hExp (S6.mk 13 2 6 3 2 2) 3 = [(S6.mk 3 2 0 4 2 2, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 0 3 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 0 3 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 2 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_520 : contrib hExp (S6.mk 13 2 10 3 0 0) 3 = [(S6.mk 3 2 4 4 0 0, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_521 : contrib hExp (S6.mk 13 3 1 1 1 9) 3 = [] := by rfl
lemma contrib_hExp_3_522 : contrib hExp (S6.mk 13 3 1 1 7 3) 3 = [] := by rfl
lemma contrib_hExp_3_523 : contrib hExp (S6.mk 13 3 1 7 1 3) 3 = [] := by rfl
lemma contrib_hExp_3_524 : contrib hExp (S6.mk 13 3 3 1 3 5) 3 = [] := by rfl
lemma contrib_hExp_3_525 : contrib hExp (S6.mk 13 3 5 1 5 1) 3 = [] := by rfl
lemma contrib_hExp_3_526 : contrib hExp (S6.mk 13 3 7 1 1 3) 3 = [(S6.mk 3 3 1 2 1 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 1 1 0 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 1 1 0 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_527 : contrib hExp (S6.mk 13 4 0 5 4 2) 3 = [] := by rfl
lemma contrib_hExp_3_528 : contrib hExp (S6.mk 13 4 2 5 0 4) 3 = [] := by rfl
lemma contrib_hExp_3_529 : contrib hExp (S6.mk 13 4 4 5 2 0) 3 = [] := by rfl
lemma contrib_hExp_3_530 : contrib hExp (S6.mk 13 5 1 3 3 3) 3 = [] := by rfl
lemma contrib_hExp_3_531 : contrib hExp (S6.mk 13 5 5 3 1 1) 3 = [] := by rfl
lemma contrib_hExp_3_532 : contrib hExp (S6.mk 13 6 0 1 0 8) 3 = [] := by rfl
lemma contrib_hExp_3_533 : contrib hExp (S6.mk 13 6 0 1 6 2) 3 = [] := by rfl
lemma contrib_hExp_3_534 : contrib hExp (S6.mk 13 6 0 7 0 2) 3 = [] := by rfl
lemma contrib_hExp_3_535 : contrib hExp (S6.mk 13 6 2 1 2 4) 3 = [] := by rfl
lemma contrib_hExp_3_536 : contrib hExp (S6.mk 13 6 4 1 4 0) 3 = [] := by rfl
lemma contrib_hExp_3_537 : contrib hExp (S6.mk 13 6 6 1 0 2) 3 = [(S6.mk 3 6 0 2 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_538 : contrib hExp (S6.mk 13 8 0 3 2 2) 3 = [] := by rfl
lemma contrib_hExp_3_539 : contrib hExp (S6.mk 13 8 4 3 0 0) 3 = [] := by rfl
lemma contrib_hExp_3_540 : contrib hExp (S6.mk 13 9 1 1 1 3) 3 = [] := by rfl
lemma contrib_hExp_3_541 : contrib hExp (S6.mk 13 12 0 1 0 2) 3 = [] := by rfl
lemma contrib_hExp_3_542 : contrib hExp (S6.mk 14 0 1 2 4 7) 3 = [] := by rfl
lemma contrib_hExp_3_543 : contrib hExp (S6.mk 14 0 1 2 10 1) 3 = [] := by rfl
lemma contrib_hExp_3_544 : contrib hExp (S6.mk 14 0 1 8 4 1) 3 = [] := by rfl
lemma contrib_hExp_3_545 : contrib hExp (S6.mk 14 0 3 2 0 9) 3 = [] := by rfl
lemma contrib_hExp_3_546 : contrib hExp (S6.mk 14 0 3 2 6 3) 3 = [] := by rfl
lemma contrib_hExp_3_547 : contrib hExp (S6.mk 14 0 3 8 0 3) 3 = [] := by rfl
lemma contrib_hExp_3_548 : contrib hExp (S6.mk 14 0 5 2 2 5) 3 = [] := by rfl
lemma contrib_hExp_3_549 : contrib hExp (S6.mk 14 0 7 2 4 1) 3 = [(S6.mk 4 0 1 3 4 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_550 : contrib hExp (S6.mk 14 0 9 2 0 3) 3 = [(S6.mk 4 0 3 3 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 2 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 2 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_551 : contrib hExp (S6.mk 14 1 0 0 1 12) 3 = [] := by rfl
lemma contrib_hExp_3_552 : contrib hExp (S6.mk 14 1 0 0 7 6) 3 = [] := by rfl
lemma contrib_hExp_3_553 : contrib hExp (S6.mk 14 1 0 0 13 0) 3 = [] := by rfl
lemma contrib_hExp_3_554 : contrib hExp (S6.mk 14 1 0 6 1 6) 3 = [] := by rfl
lemma contrib_hExp_3_555 : contrib hExp (S6.mk 14 1 0 6 7 0) 3 = [] := by rfl
lemma contrib_hExp_3_556 : contrib hExp (S6.mk 14 1 0 12 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_557 : contrib hExp (S6.mk 14 1 2 0 3 8) 3 = [] := by rfl
lemma contrib_hExp_3_558 : contrib hExp (S6.mk 14 1 2 0 9 2) 3 = [] := by rfl
lemma contrib_hExp_3_559 : contrib hExp (S6.mk 14 1 2 6 3 2) 3 = [] := by rfl
lemma contrib_hExp_3_560 : contrib hExp (S6.mk 14 1 4 0 5 4) 3 = [] := by rfl
lemma contrib_hExp_3_561 : contrib hExp (S6.mk 14 1 6 0 1 6) 3 = [(S6.mk 4 1 0 1 1 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_562 : contrib hExp (S6.mk 14 1 6 0 7 0) 3 = [(S6.mk 4 1 0 1 7 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_563 : contrib hExp (S6.mk 14 1 6 6 1 0) 3 = [(S6.mk 4 1 0 7 1 0, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 0 6 0 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 0 6 0 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_564 : contrib hExp (S6.mk 14 1 8 0 3 2) 3 = [(S6.mk 4 1 2 1 3 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_565 : contrib hExp (S6.mk 14 1 12 0 1 0) 3 = [(S6.mk 4 1 6 1 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_566 : contrib hExp (S6.mk 14 2 1 4 0 7) 3 = [] := by rfl
lemma contrib_hExp_3_567 : contrib hExp (S6.mk 14 2 1 4 6 1) 3 = [] := by rfl
lemma contrib_hExp_3_568 : contrib hExp (S6.mk 14 2 1 10 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_569 : contrib hExp (S6.mk 14 2 3 4 2 3) 3 = [] := by rfl
lemma contrib_hExp_3_570 : contrib hExp (S6.mk 14 2 7 4 0 1) 3 = [(S6.mk 4 2 1 5 0 1, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_571 : contrib hExp (S6.mk 14 3 0 2 3 6) 3 = [] := by rfl
lemma contrib_hExp_3_572 : contrib hExp (S6.mk 14 3 0 2 9 0) 3 = [] := by rfl
lemma contrib_hExp_3_573 : contrib hExp (S6.mk 14 3 0 8 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_574 : contrib hExp (S6.mk 14 3 2 2 5 2) 3 = [] := by rfl
lemma contrib_hExp_3_575 : contrib hExp (S6.mk 14 3 4 2 1 4) 3 = [] := by rfl
lemma contrib_hExp_3_576 : contrib hExp (S6.mk 14 3 6 2 3 0) 3 = [(S6.mk 4 3 0 3 3 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 0 2 2 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 0 2 2 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 1 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_577 : contrib hExp (S6.mk 14 4 1 0 2 7) 3 = [] := by rfl
lemma contrib_hExp_3_578 : contrib hExp (S6.mk 14 4 1 0 8 1) 3 = [] := by rfl
lemma contrib_hExp_3_579 : contrib hExp (S6.mk 14 4 1 6 2 1) 3 = [] := by rfl
lemma contrib_hExp_3_580 : contrib hExp (S6.mk 14 4 3 0 4 3) 3 = [] := by rfl
lemma contrib_hExp_3_581 : contrib hExp (S6.mk 14 4 5 0 0 5) 3 = [] := by rfl
lemma contrib_hExp_3_582 : contrib hExp (S6.mk 14 4 7 0 2 1) 3 = [(S6.mk 4 4 1 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_583 : contrib hExp (S6.mk 14 5 0 4 5 0) 3 = [] := by rfl
lemma contrib_hExp_3_584 : contrib hExp (S6.mk 14 5 2 4 1 2) 3 = [] := by rfl
lemma contrib_hExp_3_585 : contrib hExp (S6.mk 14 6 1 2 4 1) 3 = [] := by rfl
lemma contrib_hExp_3_586 : contrib hExp (S6.mk 14 6 3 2 0 3) 3 = [] := by rfl
lemma contrib_hExp_3_587 : contrib hExp (S6.mk 14 7 0 0 1 6) 3 = [] := by rfl
lemma contrib_hExp_3_588 : contrib hExp (S6.mk 14 7 0 0 7 0) 3 = [] := by rfl
lemma contrib_hExp_3_589 : contrib hExp (S6.mk 14 7 0 6 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_590 : contrib hExp (S6.mk 14 7 2 0 3 2) 3 = [] := by rfl
lemma contrib_hExp_3_591 : contrib hExp (S6.mk 14 7 6 0 1 0) 3 = [(S6.mk 4 7 0 1 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_592 : contrib hExp (S6.mk 14 8 1 4 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_593 : contrib hExp (S6.mk 14 9 0 2 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_594 : contrib hExp (S6.mk 14 10 1 0 2 1) 3 = [] := by rfl
lemma contrib_hExp_3_595 : contrib hExp (S6.mk 14 13 0 0 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_596 : contrib hExp (S6.mk 15 0 0 3 0 10) 3 = [] := by rfl
lemma contrib_hExp_3_597 : contrib hExp (S6.mk 15 0 0 3 6 4) 3 = [] := by rfl
lemma contrib_hExp_3_598 : contrib hExp (S6.mk 15 0 2 3 2 6) 3 = [] := by rfl
lemma contrib_hExp_3_599 : contrib hExp (S6.mk 15 0 2 3 8 0) 3 = [] := by rfl
lemma contrib_hExp_3_600 : contrib hExp (S6.mk 15 0 2 9 2 0) 3 = [] := by rfl
lemma contrib_hExp_3_601 : contrib hExp (S6.mk 15 0 4 3 4 2) 3 = [] := by rfl
lemma contrib_hExp_3_602 : contrib hExp (S6.mk 15 0 6 3 0 4) 3 = [(S6.mk 5 0 0 4 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_603 : contrib hExp (S6.mk 15 0 8 3 2 0) 3 = [(S6.mk 5 0 2 4 2 0, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_604 : contrib hExp (S6.mk 15 1 1 1 5 5) 3 = [] := by rfl
lemma contrib_hExp_3_605 : contrib hExp (S6.mk 15 1 3 1 1 7) 3 = [] := by rfl
lemma contrib_hExp_3_606 : contrib hExp (S6.mk 15 1 3 1 7 1) 3 = [] := by rfl
lemma contrib_hExp_3_607 : contrib hExp (S6.mk 15 1 3 7 1 1) 3 = [] := by rfl
lemma contrib_hExp_3_608 : contrib hExp (S6.mk 15 1 5 1 3 3) 3 = [] := by rfl
lemma contrib_hExp_3_609 : contrib hExp (S6.mk 15 1 9 1 1 1) 3 = [(S6.mk 5 1 3 2 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 1 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 1 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 1 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 1 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_610 : contrib hExp (S6.mk 15 2 0 5 2 4) 3 = [] := by rfl
lemma contrib_hExp_3_611 : contrib hExp (S6.mk 15 2 2 5 4 0) 3 = [] := by rfl
lemma contrib_hExp_3_612 : contrib hExp (S6.mk 15 2 4 5 0 2) 3 = [] := by rfl
lemma contrib_hExp_3_613 : contrib hExp (S6.mk 15 3 1 3 1 5) 3 = [] := by rfl
lemma contrib_hExp_3_614 : contrib hExp (S6.mk 15 3 3 3 3 1) 3 = [] := by rfl
lemma contrib_hExp_3_615 : contrib hExp (S6.mk 15 4 0 1 4 4) 3 = [] := by rfl
lemma contrib_hExp_3_616 : contrib hExp (S6.mk 15 4 2 1 0 6) 3 = [] := by rfl
lemma contrib_hExp_3_617 : contrib hExp (S6.mk 15 4 2 1 6 0) 3 = [] := by rfl
lemma contrib_hExp_3_618 : contrib hExp (S6.mk 15 4 2 7 0 0) 3 = [] := by rfl
lemma contrib_hExp_3_619 : contrib hExp (S6.mk 15 4 4 1 2 2) 3 = [] := by rfl
lemma contrib_hExp_3_620 : contrib hExp (S6.mk 15 4 8 1 0 0) 3 = [(S6.mk 5 4 2 2 0 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_621 : contrib hExp (S6.mk 15 6 0 3 0 4) 3 = [] := by rfl
lemma contrib_hExp_3_622 : contrib hExp (S6.mk 15 6 2 3 2 0) 3 = [] := by rfl
lemma contrib_hExp_3_623 : contrib hExp (S6.mk 15 7 3 1 1 1) 3 = [] := by rfl
lemma contrib_hExp_3_624 : contrib hExp (S6.mk 15 10 2 1 0 0) 3 = [] := by rfl
lemma contrib_hExp_3_625 : contrib hExp (S6.mk 16 0 1 4 4 3) 3 = [] := by rfl
lemma contrib_hExp_3_626 : contrib hExp (S6.mk 16 0 3 4 0 5) 3 = [] := by rfl
lemma contrib_hExp_3_627 : contrib hExp (S6.mk 16 0 5 4 2 1) 3 = [] := by rfl
lemma contrib_hExp_3_628 : contrib hExp (S6.mk 16 1 0 2 1 8) 3 = [] := by rfl
lemma contrib_hExp_3_629 : contrib hExp (S6.mk 16 1 0 2 7 2) 3 = [] := by rfl
lemma contrib_hExp_3_630 : contrib hExp (S6.mk 16 1 0 8 1 2) 3 = [] := by rfl
lemma contrib_hExp_3_631 : contrib hExp (S6.mk 16 1 2 2 3 4) 3 = [] := by rfl
lemma contrib_hExp_3_632 : contrib hExp (S6.mk 16 1 4 2 5 0) 3 = [] := by rfl
lemma contrib_hExp_3_633 : contrib hExp (S6.mk 16 1 6 2 1 2) 3 = [(S6.mk 6 1 0 3 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 2 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 2 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_634 : contrib hExp (S6.mk 16 2 1 0 0 9) 3 = [] := by rfl
lemma contrib_hExp_3_635 : contrib hExp (S6.mk 16 2 1 0 6 3) 3 = [] := by rfl
lemma contrib_hExp_3_636 : contrib hExp (S6.mk 16 2 1 6 0 3) 3 = [] := by rfl
lemma contrib_hExp_3_637 : contrib hExp (S6.mk 16 2 3 0 2 5) 3 = [] := by rfl
lemma contrib_hExp_3_638 : contrib hExp (S6.mk 16 2 5 0 4 1) 3 = [] := by rfl
lemma contrib_hExp_3_639 : contrib hExp (S6.mk 16 2 7 0 0 3) 3 = [(S6.mk 6 2 1 1 0 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_640 : contrib hExp (S6.mk 16 3 0 4 3 2) 3 = [] := by rfl
lemma contrib_hExp_3_641 : contrib hExp (S6.mk 16 3 4 4 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_642 : contrib hExp (S6.mk 16 4 1 2 2 3) 3 = [] := by rfl
lemma contrib_hExp_3_643 : contrib hExp (S6.mk 16 4 5 2 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_644 : contrib hExp (S6.mk 16 5 0 0 5 2) 3 = [] := by rfl
lemma contrib_hExp_3_645 : contrib hExp (S6.mk 16 5 2 0 1 4) 3 = [] := by rfl
lemma contrib_hExp_3_646 : contrib hExp (S6.mk 16 5 4 0 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_647 : contrib hExp (S6.mk 16 7 0 2 1 2) 3 = [] := by rfl
lemma contrib_hExp_3_648 : contrib hExp (S6.mk 16 8 1 0 0 3) 3 = [] := by rfl
lemma contrib_hExp_3_649 : contrib hExp (S6.mk 17 0 0 5 0 6) 3 = [] := by rfl
lemma contrib_hExp_3_650 : contrib hExp (S6.mk 17 0 0 5 6 0) 3 = [] := by rfl
lemma contrib_hExp_3_651 : contrib hExp (S6.mk 17 0 0 11 0 0) 3 = [] := by rfl
lemma contrib_hExp_3_652 : contrib hExp (S6.mk 17 0 2 5 2 2) 3 = [] := by rfl
lemma contrib_hExp_3_653 : contrib hExp (S6.mk 17 0 6 5 0 0) 3 = [(S6.mk 7 0 0 6 0 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_654 : contrib hExp (S6.mk 17 1 1 3 5 1) 3 = [] := by rfl
lemma contrib_hExp_3_655 : contrib hExp (S6.mk 17 1 3 3 1 3) 3 = [] := by rfl
lemma contrib_hExp_3_656 : contrib hExp (S6.mk 17 2 0 1 2 6) 3 = [] := by rfl
lemma contrib_hExp_3_657 : contrib hExp (S6.mk 17 2 0 1 8 0) 3 = [] := by rfl
lemma contrib_hExp_3_658 : contrib hExp (S6.mk 17 2 0 7 2 0) 3 = [] := by rfl
lemma contrib_hExp_3_659 : contrib hExp (S6.mk 17 2 2 1 4 2) 3 = [] := by rfl
lemma contrib_hExp_3_660 : contrib hExp (S6.mk 17 2 4 1 0 4) 3 = [] := by rfl
lemma contrib_hExp_3_661 : contrib hExp (S6.mk 17 2 6 1 2 0) 3 = [(S6.mk 7 2 0 2 2 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 1 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 1 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_662 : contrib hExp (S6.mk 17 3 1 5 1 1) 3 = [] := by rfl
lemma contrib_hExp_3_663 : contrib hExp (S6.mk 17 4 0 3 4 0) 3 = [] := by rfl
lemma contrib_hExp_3_664 : contrib hExp (S6.mk 17 4 2 3 0 2) 3 = [] := by rfl
lemma contrib_hExp_3_665 : contrib hExp (S6.mk 17 5 1 1 3 1) 3 = [] := by rfl
lemma contrib_hExp_3_666 : contrib hExp (S6.mk 17 6 0 5 0 0) 3 = [] := by rfl
lemma contrib_hExp_3_667 : contrib hExp (S6.mk 17 8 0 1 2 0) 3 = [] := by rfl
lemma contrib_hExp_3_668 : contrib hExp (S6.mk 18 0 1 0 4 5) 3 = [] := by rfl
lemma contrib_hExp_3_669 : contrib hExp (S6.mk 18 0 3 0 0 7) 3 = [] := by rfl
lemma contrib_hExp_3_670 : contrib hExp (S6.mk 18 0 3 0 6 1) 3 = [] := by rfl
lemma contrib_hExp_3_671 : contrib hExp (S6.mk 18 0 3 6 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_672 : contrib hExp (S6.mk 18 0 5 0 2 3) 3 = [] := by rfl
lemma contrib_hExp_3_673 : contrib hExp (S6.mk 18 0 9 0 0 1) 3 = [(S6.mk 8 0 3 1 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_674 : contrib hExp (S6.mk 18 1 0 4 1 4) 3 = [] := by rfl
lemma contrib_hExp_3_675 : contrib hExp (S6.mk 18 1 2 4 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_676 : contrib hExp (S6.mk 18 2 1 2 0 5) 3 = [] := by rfl
lemma contrib_hExp_3_677 : contrib hExp (S6.mk 18 2 3 2 2 1) 3 = [] := by rfl
lemma contrib_hExp_3_678 : contrib hExp (S6.mk 18 3 0 0 3 4) 3 = [] := by rfl
lemma contrib_hExp_3_679 : contrib hExp (S6.mk 18 3 2 0 5 0) 3 = [] := by rfl
lemma contrib_hExp_3_680 : contrib hExp (S6.mk 18 3 4 0 1 2) 3 = [] := by rfl
lemma contrib_hExp_3_681 : contrib hExp (S6.mk 18 5 2 2 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_682 : contrib hExp (S6.mk 18 6 3 0 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_683 : contrib hExp (S6.mk 19 0 0 1 0 8) 3 = [] := by rfl
lemma contrib_hExp_3_684 : contrib hExp (S6.mk 19 0 0 1 6 2) 3 = [] := by rfl
lemma contrib_hExp_3_685 : contrib hExp (S6.mk 19 0 0 7 0 2) 3 = [] := by rfl
lemma contrib_hExp_3_686 : contrib hExp (S6.mk 19 0 2 1 2 4) 3 = [] := by rfl
lemma contrib_hExp_3_687 : contrib hExp (S6.mk 19 0 4 1 4 0) 3 = [] := by rfl
lemma contrib_hExp_3_688 : contrib hExp (S6.mk 19 0 6 1 0 2) 3 = [(S6.mk 9 0 0 2 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_689 : contrib hExp (S6.mk 19 2 0 3 2 2) 3 = [] := by rfl
lemma contrib_hExp_3_690 : contrib hExp (S6.mk 19 2 4 3 0 0) 3 = [] := by rfl
lemma contrib_hExp_3_691 : contrib hExp (S6.mk 19 3 1 1 1 3) 3 = [] := by rfl
lemma contrib_hExp_3_692 : contrib hExp (S6.mk 19 6 0 1 0 2) 3 = [] := by rfl
lemma contrib_hExp_3_693 : contrib hExp (S6.mk 20 0 1 2 4 1) 3 = [] := by rfl
lemma contrib_hExp_3_694 : contrib hExp (S6.mk 20 0 3 2 0 3) 3 = [] := by rfl
lemma contrib_hExp_3_695 : contrib hExp (S6.mk 20 1 0 0 1 6) 3 = [] := by rfl
lemma contrib_hExp_3_696 : contrib hExp (S6.mk 20 1 0 0 7 0) 3 = [] := by rfl
lemma contrib_hExp_3_697 : contrib hExp (S6.mk 20 1 0 6 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_698 : contrib hExp (S6.mk 20 1 2 0 3 2) 3 = [] := by rfl
lemma contrib_hExp_3_699 : contrib hExp (S6.mk 20 1 6 0 1 0) 3 = [(S6.mk 10 1 0 1 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_3_700 : contrib hExp (S6.mk 20 2 1 4 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_701 : contrib hExp (S6.mk 20 3 0 2 3 0) 3 = [] := by rfl
lemma contrib_hExp_3_702 : contrib hExp (S6.mk 20 4 1 0 2 1) 3 = [] := by rfl
lemma contrib_hExp_3_703 : contrib hExp (S6.mk 20 7 0 0 1 0) 3 = [] := by rfl
lemma contrib_hExp_3_704 : contrib hExp (S6.mk 21 0 0 3 0 4) 3 = [] := by rfl
lemma contrib_hExp_3_705 : contrib hExp (S6.mk 21 0 2 3 2 0) 3 = [] := by rfl
lemma contrib_hExp_3_706 : contrib hExp (S6.mk 21 1 3 1 1 1) 3 = [] := by rfl
lemma contrib_hExp_3_707 : contrib hExp (S6.mk 21 4 2 1 0 0) 3 = [] := by rfl
lemma contrib_hExp_3_708 : contrib hExp (S6.mk 22 1 0 2 1 2) 3 = [] := by rfl
lemma contrib_hExp_3_709 : contrib hExp (S6.mk 22 2 1 0 0 3) 3 = [] := by rfl
lemma contrib_hExp_3_710 : contrib hExp (S6.mk 23 0 0 5 0 0) 3 = [] := by rfl
lemma contrib_hExp_3_711 : contrib hExp (S6.mk 23 2 0 1 2 0) 3 = [] := by rfl
lemma contrib_hExp_3_712 : contrib hExp (S6.mk 24 0 3 0 0 1) 3 = [] := by rfl
lemma contrib_hExp_3_713 : contrib hExp (S6.mk 25 0 0 1 0 2) 3 = [] := by rfl
lemma contrib_hExp_3_714 : contrib hExp (S6.mk 26 1 0 0 1 0) 3 = [] := by rfl

lemma contrib_h2Exp1_0_0 : contrib (h2Exp 1) (S6.mk 0 0 9 6 0 13) 0 = [] := by rfl
lemma contrib_h2Exp1_0_1 : contrib (h2Exp 1) (S6.mk 0 0 9 6 6 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_2 : contrib (h2Exp 1) (S6.mk 0 0 9 6 12 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_3 : contrib (h2Exp 1) (S6.mk 0 0 9 12 0 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_4 : contrib (h2Exp 1) (S6.mk 0 0 9 12 6 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_5 : contrib (h2Exp 1) (S6.mk 0 0 9 18 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_6 : contrib (h2Exp 1) (S6.mk 0 0 11 6 8 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_7 : contrib (h2Exp 1) (S6.mk 0 0 11 12 2 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_8 : contrib (h2Exp 1) (S6.mk 0 0 15 6 0 7) 0 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_9 : contrib (h2Exp 1) (S6.mk 0 0 15 6 6 1) 0 = [(S6.mk 1 0 1 5 6 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_10 : contrib (h2Exp 1) (S6.mk 0 0 17 6 2 3) 0 = [(S6.mk 1 0 3 5 2 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_11 : contrib (h2Exp 1) (S6.mk 0 0 21 6 0 1) 0 = [(S6.mk 1 0 7 5 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_12 : contrib (h2Exp 1) (S6.mk 0 1 12 4 1 10) 0 = [] := by rfl
lemma contrib_h2Exp1_0_13 : contrib (h2Exp 1) (S6.mk 0 1 14 4 3 6) 0 = [(S6.mk 1 1 0 3 3 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_14 : contrib (h2Exp 1) (S6.mk 0 1 16 4 5 2) 0 = [(S6.mk 1 1 2 3 5 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_15 : contrib (h2Exp 1) (S6.mk 0 1 18 4 1 4) 0 = [(S6.mk 1 1 4 3 1 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_16 : contrib (h2Exp 1) (S6.mk 0 2 11 2 4 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_17 : contrib (h2Exp 1) (S6.mk 0 2 11 2 10 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_18 : contrib (h2Exp 1) (S6.mk 0 2 11 8 4 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_19 : contrib (h2Exp 1) (S6.mk 0 2 13 2 0 11) 0 = [] := by rfl
lemma contrib_h2Exp1_0_20 : contrib (h2Exp 1) (S6.mk 0 2 15 2 2 7) 0 = [(S6.mk 1 2 1 1 2 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_21 : contrib (h2Exp 1) (S6.mk 0 2 17 2 4 3) 0 = [(S6.mk 1 2 3 1 4 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_22 : contrib (h2Exp 1) (S6.mk 0 2 19 2 0 5) 0 = [(S6.mk 1 2 5 1 0 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_23 : contrib (h2Exp 1) (S6.mk 0 3 10 6 1 8) 0 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_24 : contrib (h2Exp 1) (S6.mk 0 3 10 12 1 2) 0 = [(S6.mk 1 0 1 11 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_25 : contrib (h2Exp 1) (S6.mk 0 3 12 6 3 4) 0 = [(S6.mk 1 0 3 5 2 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_26 : contrib (h2Exp 1) (S6.mk 0 3 16 6 1 2) 0 = [(S6.mk 1 0 7 5 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 3 2 5 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_27 : contrib (h2Exp 1) (S6.mk 0 4 11 4 6 3) 0 = [(S6.mk 1 1 2 3 5 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_28 : contrib (h2Exp 1) (S6.mk 0 4 13 4 2 5) 0 = [(S6.mk 1 1 4 3 1 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_29 : contrib (h2Exp 1) (S6.mk 0 4 17 4 0 3) 0 = [(S6.mk 1 4 3 3 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_30 : contrib (h2Exp 1) (S6.mk 0 5 10 2 3 8) 0 = [(S6.mk 1 2 1 1 2 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_31 : contrib (h2Exp 1) (S6.mk 0 5 12 2 5 4) 0 = [(S6.mk 1 2 3 1 4 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_32 : contrib (h2Exp 1) (S6.mk 0 5 14 2 1 6) 0 = [(S6.mk 1 2 5 1 0 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 0 1 1 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_33 : contrib (h2Exp 1) (S6.mk 0 5 16 2 3 2) 0 = [(S6.mk 1 2 7 1 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 2 1 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_34 : contrib (h2Exp 1) (S6.mk 0 6 9 6 0 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_35 : contrib (h2Exp 1) (S6.mk 0 6 9 6 6 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_36 : contrib (h2Exp 1) (S6.mk 0 6 9 12 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_37 : contrib (h2Exp 1) (S6.mk 0 6 11 6 2 3) 0 = [(S6.mk 1 3 2 5 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_38 : contrib (h2Exp 1) (S6.mk 0 7 10 4 5 2) 0 = [(S6.mk 1 4 1 3 4 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_39 : contrib (h2Exp 1) (S6.mk 0 7 12 4 1 4) 0 = [(S6.mk 1 4 3 3 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_40 : contrib (h2Exp 1) (S6.mk 0 8 11 2 4 3) 0 = [(S6.mk 1 5 2 1 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_41 : contrib (h2Exp 1) (S6.mk 0 8 13 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_42 : contrib (h2Exp 1) (S6.mk 0 12 9 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_43 : contrib (h2Exp 1) (S6.mk 1 0 12 7 0 8) 0 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_44 : contrib (h2Exp 1) (S6.mk 1 0 12 7 6 2) 0 = [(S6.mk 1 0 1 5 6 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_45 : contrib (h2Exp 1) (S6.mk 1 0 14 7 2 4) 0 = [(S6.mk 1 0 3 5 2 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 0 0 6 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_46 : contrib (h2Exp 1) (S6.mk 1 0 18 7 0 2) 0 = [(S6.mk 1 0 7 5 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 0 4 6 0 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_47 : contrib (h2Exp 1) (S6.mk 1 1 13 5 5 3) 0 = [(S6.mk 1 1 2 3 5 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_48 : contrib (h2Exp 1) (S6.mk 1 1 15 5 1 5) 0 = [(S6.mk 1 1 4 3 1 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 1 1 4 1 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_49 : contrib (h2Exp 1) (S6.mk 1 2 12 3 2 8) 0 = [(S6.mk 1 2 1 1 2 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_50 : contrib (h2Exp 1) (S6.mk 1 2 12 9 2 2) 0 = [(S6.mk 1 2 1 7 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_51 : contrib (h2Exp 1) (S6.mk 1 2 14 3 4 4) 0 = [(S6.mk 1 2 3 1 4 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 2 0 2 4 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_52 : contrib (h2Exp 1) (S6.mk 1 2 18 3 2 2) 0 = [(S6.mk 1 2 7 1 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 2 4 2 2 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_53 : contrib (h2Exp 1) (S6.mk 1 3 7 1 7 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_54 : contrib (h2Exp 1) (S6.mk 1 3 7 1 13 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_55 : contrib (h2Exp 1) (S6.mk 1 3 7 7 7 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_56 : contrib (h2Exp 1) (S6.mk 1 3 9 1 3 11) 0 = [(S6.mk 2 0 0 0 2 9, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_57 : contrib (h2Exp 1) (S6.mk 1 3 9 1 9 5) 0 = [(S6.mk 2 0 0 0 8 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_58 : contrib (h2Exp 1) (S6.mk 1 3 9 7 3 5) 0 = [(S6.mk 2 0 0 6 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_59 : contrib (h2Exp 1) (S6.mk 1 3 11 1 5 7) 0 = [(S6.mk 2 0 2 0 4 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_60 : contrib (h2Exp 1) (S6.mk 1 3 11 1 11 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_61 : contrib (h2Exp 1) (S6.mk 1 3 11 7 5 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_62 : contrib (h2Exp 1) (S6.mk 1 3 13 1 1 9) 0 = [(S6.mk 2 0 4 0 0 7, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_63 : contrib (h2Exp 1) (S6.mk 1 3 13 1 7 3) 0 = [(S6.mk 2 0 4 0 6 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_64 : contrib (h2Exp 1) (S6.mk 1 3 13 7 1 3) 0 = [(S6.mk 1 3 2 5 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 0 4 6 0 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_65 : contrib (h2Exp 1) (S6.mk 1 3 15 1 3 5) 0 = [(S6.mk 2 0 6 0 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 3 1 0 3 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_66 : contrib (h2Exp 1) (S6.mk 1 3 17 1 5 1) 0 = [(S6.mk 2 3 3 0 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_67 : contrib (h2Exp 1) (S6.mk 1 4 8 5 6 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_68 : contrib (h2Exp 1) (S6.mk 1 4 10 5 2 6) 0 = [(S6.mk 2 1 1 4 1 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_69 : contrib (h2Exp 1) (S6.mk 1 4 12 5 4 2) 0 = [(S6.mk 1 4 1 3 4 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 1 3 4 3 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_70 : contrib (h2Exp 1) (S6.mk 1 5 7 3 3 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_71 : contrib (h2Exp 1) (S6.mk 1 5 7 3 9 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_72 : contrib (h2Exp 1) (S6.mk 1 5 7 9 3 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_73 : contrib (h2Exp 1) (S6.mk 1 5 9 3 5 5) 0 = [(S6.mk 2 2 0 2 4 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_74 : contrib (h2Exp 1) (S6.mk 1 5 11 3 1 7) 0 = [(S6.mk 1 5 0 1 1 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 2 2 2 0 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_75 : contrib (h2Exp 1) (S6.mk 1 5 11 3 7 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_76 : contrib (h2Exp 1) (S6.mk 1 5 11 9 1 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_77 : contrib (h2Exp 1) (S6.mk 1 5 13 3 3 3) 0 = [(S6.mk 1 5 2 1 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 2 4 2 2 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_78 : contrib (h2Exp 1) (S6.mk 1 5 17 3 1 1) 0 = [(S6.mk 2 5 3 2 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_79 : contrib (h2Exp 1) (S6.mk 1 6 6 1 6 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_80 : contrib (h2Exp 1) (S6.mk 1 6 6 1 12 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_81 : contrib (h2Exp 1) (S6.mk 1 6 6 7 6 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_82 : contrib (h2Exp 1) (S6.mk 1 6 8 1 2 10) 0 = [] := by rfl
lemma contrib_h2Exp1_0_83 : contrib (h2Exp 1) (S6.mk 1 6 8 1 8 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_84 : contrib (h2Exp 1) (S6.mk 1 6 8 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_85 : contrib (h2Exp 1) (S6.mk 1 6 10 1 4 6) 0 = [(S6.mk 2 3 1 0 3 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_86 : contrib (h2Exp 1) (S6.mk 1 6 10 1 10 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_87 : contrib (h2Exp 1) (S6.mk 1 6 10 7 4 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_88 : contrib (h2Exp 1) (S6.mk 1 6 12 1 6 2) 0 = [(S6.mk 2 3 3 0 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_89 : contrib (h2Exp 1) (S6.mk 1 6 14 1 2 4) 0 = [(S6.mk 2 3 5 0 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 6 0 0 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_90 : contrib (h2Exp 1) (S6.mk 1 7 7 5 5 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_91 : contrib (h2Exp 1) (S6.mk 1 7 9 5 1 5) 0 = [(S6.mk 2 4 0 4 0 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_92 : contrib (h2Exp 1) (S6.mk 1 7 11 5 3 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_93 : contrib (h2Exp 1) (S6.mk 1 8 6 3 2 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_94 : contrib (h2Exp 1) (S6.mk 1 8 6 3 8 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_95 : contrib (h2Exp 1) (S6.mk 1 8 6 9 2 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_96 : contrib (h2Exp 1) (S6.mk 1 8 8 3 4 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_97 : contrib (h2Exp 1) (S6.mk 1 8 10 3 6 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_98 : contrib (h2Exp 1) (S6.mk 1 8 12 3 2 2) 0 = [(S6.mk 1 8 1 1 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 5 3 2 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_99 : contrib (h2Exp 1) (S6.mk 1 9 7 1 1 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_100 : contrib (h2Exp 1) (S6.mk 1 9 9 1 3 5) 0 = [(S6.mk 2 6 0 0 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_101 : contrib (h2Exp 1) (S6.mk 1 9 11 1 5 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_102 : contrib (h2Exp 1) (S6.mk 1 9 13 1 1 3) 0 = [(S6.mk 2 6 4 0 0 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_103 : contrib (h2Exp 1) (S6.mk 1 10 6 5 4 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_104 : contrib (h2Exp 1) (S6.mk 1 10 10 5 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_105 : contrib (h2Exp 1) (S6.mk 1 11 7 3 3 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_106 : contrib (h2Exp 1) (S6.mk 1 11 11 3 1 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_107 : contrib (h2Exp 1) (S6.mk 1 12 8 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_108 : contrib (h2Exp 1) (S6.mk 1 14 6 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_109 : contrib (h2Exp 1) (S6.mk 2 0 9 2 6 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_110 : contrib (h2Exp 1) (S6.mk 2 0 9 8 6 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_111 : contrib (h2Exp 1) (S6.mk 2 0 11 2 2 11) 0 = [(S6.mk 2 0 0 0 2 9, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_112 : contrib (h2Exp 1) (S6.mk 2 0 11 8 2 5) 0 = [(S6.mk 2 0 0 6 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_113 : contrib (h2Exp 1) (S6.mk 2 0 13 2 4 7) 0 = [(S6.mk 2 0 2 0 4 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_114 : contrib (h2Exp 1) (S6.mk 2 0 13 2 10 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_115 : contrib (h2Exp 1) (S6.mk 2 0 15 2 6 3) 0 = [(S6.mk 2 0 4 0 6 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 1 1 6 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_116 : contrib (h2Exp 1) (S6.mk 2 0 17 2 2 5) 0 = [(S6.mk 2 0 6 0 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 3 1 2 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_117 : contrib (h2Exp 1) (S6.mk 2 1 12 6 1 6) 0 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 1 1 4 1 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_118 : contrib (h2Exp 1) (S6.mk 2 1 14 6 3 2) 0 = [(S6.mk 1 0 3 5 2 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 1 3 4 3 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 1 0 5 3 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_119 : contrib (h2Exp 1) (S6.mk 2 2 9 4 2 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_120 : contrib (h2Exp 1) (S6.mk 2 2 9 4 8 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_121 : contrib (h2Exp 1) (S6.mk 2 2 9 10 2 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_122 : contrib (h2Exp 1) (S6.mk 2 2 11 4 4 5) 0 = [(S6.mk 1 1 0 3 3 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 2 0 2 4 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_123 : contrib (h2Exp 1) (S6.mk 2 2 13 4 6 1) 0 = [(S6.mk 1 1 2 3 5 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_124 : contrib (h2Exp 1) (S6.mk 2 2 15 4 2 3) 0 = [(S6.mk 1 1 4 3 1 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 2 4 2 2 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 2 1 3 2 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_125 : contrib (h2Exp 1) (S6.mk 2 3 8 2 5 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_126 : contrib (h2Exp 1) (S6.mk 2 3 8 2 11 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_127 : contrib (h2Exp 1) (S6.mk 2 3 8 8 5 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_128 : contrib (h2Exp 1) (S6.mk 2 3 10 2 1 10) 0 = [(S6.mk 3 0 1 1 0 8, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_129 : contrib (h2Exp 1) (S6.mk 2 3 10 2 7 4) 0 = [(S6.mk 3 0 1 1 6 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_130 : contrib (h2Exp 1) (S6.mk 2 3 12 2 3 6) 0 = [(S6.mk 1 2 1 1 2 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 3 1 0 3 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 3 1 2 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_131 : contrib (h2Exp 1) (S6.mk 2 3 14 2 5 2) 0 = [(S6.mk 1 2 3 1 4 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 3 3 0 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 5 1 4 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 0 1 5 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_132 : contrib (h2Exp 1) (S6.mk 2 3 16 2 1 4) 0 = [(S6.mk 1 2 5 1 0 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 3 5 0 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 7 1 0 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 2 1 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_133 : contrib (h2Exp 1) (S6.mk 2 4 7 6 2 7) 0 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_134 : contrib (h2Exp 1) (S6.mk 2 4 7 6 8 1) 0 = [(S6.mk 1 0 1 5 6 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_135 : contrib (h2Exp 1) (S6.mk 2 4 9 6 4 3) 0 = [(S6.mk 1 0 3 5 2 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 1 0 5 3 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_136 : contrib (h2Exp 1) (S6.mk 2 4 13 6 2 1) 0 = [(S6.mk 1 0 7 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 3 2 5 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_137 : contrib (h2Exp 1) (S6.mk 2 5 8 4 7 2) 0 = [(S6.mk 1 1 2 3 5 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_138 : contrib (h2Exp 1) (S6.mk 2 5 14 4 1 2) 0 = [(S6.mk 1 4 3 3 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 5 3 2 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 2 5 3 0 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 5 0 3 1 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_139 : contrib (h2Exp 1) (S6.mk 2 6 7 2 10 1) 0 = [(S6.mk 1 2 1 1 8 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_140 : contrib (h2Exp 1) (S6.mk 2 6 7 8 4 1) 0 = [(S6.mk 1 2 1 7 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_141 : contrib (h2Exp 1) (S6.mk 2 6 9 2 6 3) 0 = [(S6.mk 1 2 3 1 4 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 0 1 5 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_142 : contrib (h2Exp 1) (S6.mk 2 6 11 2 2 5) 0 = [(S6.mk 1 2 5 1 0 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 0 1 1 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 6 0 0 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 3 2 1 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_143 : contrib (h2Exp 1) (S6.mk 2 6 13 2 4 1) 0 = [(S6.mk 1 2 7 1 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 2 1 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_144 : contrib (h2Exp 1) (S6.mk 2 7 6 6 1 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_145 : contrib (h2Exp 1) (S6.mk 2 7 6 6 7 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_146 : contrib (h2Exp 1) (S6.mk 2 7 6 12 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_147 : contrib (h2Exp 1) (S6.mk 2 7 8 6 3 2) 0 = [(S6.mk 1 3 2 5 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_148 : contrib (h2Exp 1) (S6.mk 2 9 6 2 3 6) 0 = [(S6.mk 1 5 0 1 1 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_149 : contrib (h2Exp 1) (S6.mk 2 9 6 2 9 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_150 : contrib (h2Exp 1) (S6.mk 2 9 6 8 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_151 : contrib (h2Exp 1) (S6.mk 2 9 8 2 5 2) 0 = [(S6.mk 1 5 2 1 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_152 : contrib (h2Exp 1) (S6.mk 2 9 12 2 3 0) 0 = [(S6.mk 1 8 1 1 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_153 : contrib (h2Exp 1) (S6.mk 2 10 7 6 2 1) 0 = [(S6.mk 1 6 1 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_154 : contrib (h2Exp 1) (S6.mk 2 11 6 4 5 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_155 : contrib (h2Exp 1) (S6.mk 2 11 8 4 1 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_156 : contrib (h2Exp 1) (S6.mk 2 12 7 2 4 1) 0 = [(S6.mk 1 8 1 1 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_157 : contrib (h2Exp 1) (S6.mk 2 15 6 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_158 : contrib (h2Exp 1) (S6.mk 3 0 12 3 6 4) 0 = [(S6.mk 3 0 1 1 6 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_159 : contrib (h2Exp 1) (S6.mk 3 1 9 1 1 13) 0 = [] := by rfl
lemma contrib_h2Exp1_0_160 : contrib (h2Exp 1) (S6.mk 3 1 9 1 7 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_161 : contrib (h2Exp 1) (S6.mk 3 1 9 1 13 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_162 : contrib (h2Exp 1) (S6.mk 3 1 9 7 1 7) 0 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_163 : contrib (h2Exp 1) (S6.mk 3 1 9 7 7 1) 0 = [(S6.mk 1 0 1 5 6 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_164 : contrib (h2Exp 1) (S6.mk 3 1 9 13 1 1) 0 = [(S6.mk 1 0 1 11 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_165 : contrib (h2Exp 1) (S6.mk 3 1 15 1 7 1) 0 = [(S6.mk 2 0 4 0 6 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 1 0 7 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_166 : contrib (h2Exp 1) (S6.mk 3 3 11 3 5 3) 0 = [(S6.mk 1 2 3 1 4 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 2 0 2 4 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 3 0 1 5 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 0 2 2 4 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_167 : contrib (h2Exp 1) (S6.mk 3 3 15 3 3 1) 0 = [(S6.mk 1 2 7 1 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 2 4 2 2 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 3 1 2 3 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_168 : contrib (h2Exp 1) (S6.mk 4 0 9 4 6 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_169 : contrib (h2Exp 1) (S6.mk 4 0 11 4 2 7) 0 = [(S6.mk 4 0 0 2 2 5, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_170 : contrib (h2Exp 1) (S6.mk 4 0 11 4 8 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_171 : contrib (h2Exp 1) (S6.mk 4 0 11 10 2 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_172 : contrib (h2Exp 1) (S6.mk 4 0 17 4 2 1) 0 = [(S6.mk 5 0 3 3 2 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_173 : contrib (h2Exp 1) (S6.mk 4 1 6 2 7 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_174 : contrib (h2Exp 1) (S6.mk 4 1 6 2 13 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_175 : contrib (h2Exp 1) (S6.mk 4 1 6 8 7 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_176 : contrib (h2Exp 1) (S6.mk 4 1 8 2 3 10) 0 = [(S6.mk 2 0 0 0 2 9, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_177 : contrib (h2Exp 1) (S6.mk 4 1 8 2 9 4) 0 = [(S6.mk 2 0 0 0 8 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_178 : contrib (h2Exp 1) (S6.mk 4 1 8 8 3 4) 0 = [(S6.mk 2 0 0 6 2 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_179 : contrib (h2Exp 1) (S6.mk 4 1 10 2 5 6) 0 = [(S6.mk 2 0 2 0 4 5, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_180 : contrib (h2Exp 1) (S6.mk 4 1 10 2 11 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_181 : contrib (h2Exp 1) (S6.mk 4 1 10 8 5 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_182 : contrib (h2Exp 1) (S6.mk 4 1 12 2 7 2) 0 = [(S6.mk 2 0 4 0 6 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 1 1 6 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 1 0 7 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_183 : contrib (h2Exp 1) (S6.mk 4 1 14 2 3 4) 0 = [(S6.mk 2 0 6 0 2 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 3 1 2 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 3 0 3 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 5 1 0 1 3 3, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_184 : contrib (h2Exp 1) (S6.mk 4 1 16 2 5 0) 0 = [(S6.mk 3 0 5 1 4 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_185 : contrib (h2Exp 1) (S6.mk 4 1 18 2 1 2) 0 = [(S6.mk 2 0 10 0 0 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 7 1 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 7 0 1 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 5 1 4 1 1 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_186 : contrib (h2Exp 1) (S6.mk 4 2 7 0 6 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_187 : contrib (h2Exp 1) (S6.mk 4 2 7 0 12 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_188 : contrib (h2Exp 1) (S6.mk 4 2 7 6 6 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_189 : contrib (h2Exp 1) (S6.mk 4 2 9 0 2 11) 0 = [] := by rfl
lemma contrib_h2Exp1_0_190 : contrib (h2Exp 1) (S6.mk 4 2 9 0 8 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_191 : contrib (h2Exp 1) (S6.mk 4 2 9 6 2 5) 0 = [(S6.mk 2 1 1 4 1 4, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_192 : contrib (h2Exp 1) (S6.mk 4 2 11 0 4 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_193 : contrib (h2Exp 1) (S6.mk 4 2 11 0 10 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_194 : contrib (h2Exp 1) (S6.mk 4 2 11 6 4 1) 0 = [(S6.mk 2 1 3 4 3 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 1 0 5 3 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_195 : contrib (h2Exp 1) (S6.mk 4 2 13 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_196 : contrib (h2Exp 1) (S6.mk 4 2 15 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_197 : contrib (h2Exp 1) (S6.mk 4 2 17 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_198 : contrib (h2Exp 1) (S6.mk 4 3 6 4 3 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_199 : contrib (h2Exp 1) (S6.mk 4 3 6 4 9 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_200 : contrib (h2Exp 1) (S6.mk 4 3 6 10 3 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_201 : contrib (h2Exp 1) (S6.mk 4 3 8 4 5 4) 0 = [(S6.mk 2 2 0 2 4 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_202 : contrib (h2Exp 1) (S6.mk 4 3 10 4 7 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_203 : contrib (h2Exp 1) (S6.mk 4 3 12 4 3 2) 0 = [(S6.mk 2 2 4 2 2 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 2 1 3 2 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 3 1 2 3 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 5 0 3 3 2 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_204 : contrib (h2Exp 1) (S6.mk 4 4 7 2 2 9) 0 = [(S6.mk 3 0 1 1 0 8, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_205 : contrib (h2Exp 1) (S6.mk 4 4 7 2 8 3) 0 = [(S6.mk 3 0 1 1 6 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_206 : contrib (h2Exp 1) (S6.mk 4 4 7 8 2 3) 0 = [(S6.mk 3 0 1 7 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_207 : contrib (h2Exp 1) (S6.mk 4 4 9 2 4 5) 0 = [(S6.mk 2 3 1 0 3 4, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 3 1 2 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 0 1 3 3, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_208 : contrib (h2Exp 1) (S6.mk 4 4 11 2 6 1) 0 = [(S6.mk 2 3 3 0 5 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 5 1 4 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 0 1 5 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_209 : contrib (h2Exp 1) (S6.mk 4 4 13 2 2 3) 0 = [(S6.mk 2 3 5 0 1 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 7 1 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 2 1 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 4 2 0 2 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 5 1 4 1 1 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_210 : contrib (h2Exp 1) (S6.mk 4 5 6 0 5 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_211 : contrib (h2Exp 1) (S6.mk 4 5 6 0 11 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_212 : contrib (h2Exp 1) (S6.mk 4 5 6 6 5 2) 0 = [(S6.mk 3 1 0 5 3 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_213 : contrib (h2Exp 1) (S6.mk 4 5 8 0 1 10) 0 = [] := by rfl
lemma contrib_h2Exp1_0_214 : contrib (h2Exp 1) (S6.mk 4 5 8 0 7 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_215 : contrib (h2Exp 1) (S6.mk 4 5 8 6 1 4) 0 = [(S6.mk 2 4 0 4 0 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_216 : contrib (h2Exp 1) (S6.mk 4 5 10 0 3 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_217 : contrib (h2Exp 1) (S6.mk 4 5 10 0 9 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_218 : contrib (h2Exp 1) (S6.mk 4 5 10 6 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_219 : contrib (h2Exp 1) (S6.mk 4 5 12 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_220 : contrib (h2Exp 1) (S6.mk 4 5 14 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_221 : contrib (h2Exp 1) (S6.mk 4 5 16 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_222 : contrib (h2Exp 1) (S6.mk 4 6 7 4 4 3) 0 = [(S6.mk 3 2 1 3 2 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_223 : contrib (h2Exp 1) (S6.mk 4 6 9 4 0 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_224 : contrib (h2Exp 1) (S6.mk 4 6 11 4 2 1) 0 = [(S6.mk 2 5 3 2 1 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 2 5 3 0 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 5 0 3 1 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_225 : contrib (h2Exp 1) (S6.mk 4 7 6 2 1 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_226 : contrib (h2Exp 1) (S6.mk 4 7 6 2 7 2) 0 = [(S6.mk 3 3 0 1 5 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_227 : contrib (h2Exp 1) (S6.mk 4 7 6 8 1 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_228 : contrib (h2Exp 1) (S6.mk 4 7 8 2 3 4) 0 = [(S6.mk 2 6 0 0 2 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 3 2 1 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_229 : contrib (h2Exp 1) (S6.mk 4 7 10 2 5 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_230 : contrib (h2Exp 1) (S6.mk 4 7 12 2 1 2) 0 = [(S6.mk 2 6 4 0 0 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 6 1 1 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 7 1 0 1 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 5 4 3 1 0 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_231 : contrib (h2Exp 1) (S6.mk 4 8 7 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_232 : contrib (h2Exp 1) (S6.mk 4 8 7 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_233 : contrib (h2Exp 1) (S6.mk 4 8 9 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_234 : contrib (h2Exp 1) (S6.mk 4 8 11 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_235 : contrib (h2Exp 1) (S6.mk 4 8 13 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_236 : contrib (h2Exp 1) (S6.mk 4 9 6 4 3 2) 0 = [(S6.mk 3 5 0 3 1 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_237 : contrib (h2Exp 1) (S6.mk 4 9 10 4 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_238 : contrib (h2Exp 1) (S6.mk 4 10 7 2 2 3) 0 = [(S6.mk 3 6 1 1 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_239 : contrib (h2Exp 1) (S6.mk 4 10 11 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_240 : contrib (h2Exp 1) (S6.mk 4 11 6 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_241 : contrib (h2Exp 1) (S6.mk 4 11 8 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_242 : contrib (h2Exp 1) (S6.mk 4 11 10 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_243 : contrib (h2Exp 1) (S6.mk 4 13 6 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_244 : contrib (h2Exp 1) (S6.mk 4 14 7 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_245 : contrib (h2Exp 1) (S6.mk 5 0 10 5 4 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_246 : contrib (h2Exp 1) (S6.mk 5 0 12 5 0 6) 0 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 0 1 3 0 4, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_247 : contrib (h2Exp 1) (S6.mk 5 0 14 5 2 2) 0 = [(S6.mk 1 0 3 5 2 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 0 3 3 2 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 0 4 2 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_248 : contrib (h2Exp 1) (S6.mk 5 1 7 3 5 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_249 : contrib (h2Exp 1) (S6.mk 5 1 7 3 11 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_250 : contrib (h2Exp 1) (S6.mk 5 1 7 9 5 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_251 : contrib (h2Exp 1) (S6.mk 5 1 9 3 1 9) 0 = [(S6.mk 3 0 1 1 0 8, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_252 : contrib (h2Exp 1) (S6.mk 5 1 9 3 7 3) 0 = [(S6.mk 3 0 1 1 6 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_253 : contrib (h2Exp 1) (S6.mk 5 1 9 9 1 3) 0 = [(S6.mk 3 0 1 7 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_254 : contrib (h2Exp 1) (S6.mk 5 1 11 3 3 5) 0 = [(S6.mk 1 1 0 3 3 5, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 0 3 1 2 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 0 0 2 2 5, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 1 0 1 3 3, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_255 : contrib (h2Exp 1) (S6.mk 5 1 13 3 5 1) 0 = [(S6.mk 1 1 2 3 5 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 0 5 1 4 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 0 2 2 4 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_256 : contrib (h2Exp 1) (S6.mk 5 1 15 3 1 3) 0 = [(S6.mk 1 1 4 3 1 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 0 7 1 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 0 4 2 0 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 1 4 1 1 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 1 1 2 1 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_257 : contrib (h2Exp 1) (S6.mk 5 2 6 7 2 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_258 : contrib (h2Exp 1) (S6.mk 5 2 6 13 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_259 : contrib (h2Exp 1) (S6.mk 5 2 8 1 4 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_260 : contrib (h2Exp 1) (S6.mk 5 2 8 1 10 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_261 : contrib (h2Exp 1) (S6.mk 5 2 8 7 4 2) 0 = [(S6.mk 3 1 0 5 3 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_262 : contrib (h2Exp 1) (S6.mk 5 2 10 1 0 10) 0 = [] := by rfl
lemma contrib_h2Exp1_0_263 : contrib (h2Exp 1) (S6.mk 5 2 10 1 6 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_264 : contrib (h2Exp 1) (S6.mk 5 2 10 7 0 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_265 : contrib (h2Exp 1) (S6.mk 5 2 12 1 2 6) 0 = [(S6.mk 1 2 1 1 2 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 1 0 1 6, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_266 : contrib (h2Exp 1) (S6.mk 5 2 12 7 2 0) 0 = [(S6.mk 1 2 1 7 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 1 6 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_267 : contrib (h2Exp 1) (S6.mk 5 2 14 1 4 2) 0 = [(S6.mk 1 2 3 1 4 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 3 0 3 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 2 0 0 4 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_268 : contrib (h2Exp 1) (S6.mk 5 2 16 1 0 4) 0 = [(S6.mk 1 2 5 1 0 4, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 2 2 0 0 3, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_269 : contrib (h2Exp 1) (S6.mk 5 3 7 5 1 7) 0 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_270 : contrib (h2Exp 1) (S6.mk 5 3 7 5 7 1) 0 = [(S6.mk 1 0 1 5 6 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_271 : contrib (h2Exp 1) (S6.mk 5 3 7 11 1 1) 0 = [(S6.mk 1 0 1 11 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_272 : contrib (h2Exp 1) (S6.mk 5 3 9 5 3 3) 0 = [(S6.mk 1 0 3 5 2 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 2 1 3 2 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 0 4 2 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_273 : contrib (h2Exp 1) (S6.mk 5 3 13 5 1 1) 0 = [(S6.mk 1 0 7 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 3 2 5 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 2 5 3 0 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 2 2 4 0 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_274 : contrib (h2Exp 1) (S6.mk 5 4 6 3 4 6) 0 = [(S6.mk 1 1 0 3 3 5, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 0 2 2 5, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_275 : contrib (h2Exp 1) (S6.mk 5 4 6 3 10 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_276 : contrib (h2Exp 1) (S6.mk 5 4 6 9 4 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_277 : contrib (h2Exp 1) (S6.mk 5 4 8 3 6 2) 0 = [(S6.mk 1 1 2 3 5 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 0 1 5 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 0 2 2 4 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_278 : contrib (h2Exp 1) (S6.mk 5 4 10 3 2 4) 0 = [(S6.mk 1 1 4 3 1 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 2 1 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 0 4 2 0 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 1 2 1 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_279 : contrib (h2Exp 1) (S6.mk 5 4 12 3 4 0) 0 = [(S6.mk 1 4 1 3 4 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 3 1 2 3 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_280 : contrib (h2Exp 1) (S6.mk 5 4 14 3 0 2) 0 = [(S6.mk 1 4 3 3 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 4 3 1 0 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 4 0 2 0 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_281 : contrib (h2Exp 1) (S6.mk 5 5 7 1 3 7) 0 = [(S6.mk 1 2 1 1 2 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 1 0 1 6, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_282 : contrib (h2Exp 1) (S6.mk 5 5 7 1 9 1) 0 = [(S6.mk 1 2 1 1 8 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 1 0 7 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_283 : contrib (h2Exp 1) (S6.mk 5 5 7 7 3 1) 0 = [(S6.mk 1 2 1 7 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 1 6 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_284 : contrib (h2Exp 1) (S6.mk 5 5 9 1 5 3) 0 = [(S6.mk 1 2 3 1 4 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 3 0 3 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 0 0 4 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_285 : contrib (h2Exp 1) (S6.mk 5 5 11 1 1 5) 0 = [(S6.mk 1 2 5 1 0 4, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 0 1 1 5, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 4 0 0 0 5, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 2 2 0 0 3, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_286 : contrib (h2Exp 1) (S6.mk 5 5 13 1 3 1) 0 = [(S6.mk 1 2 7 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 2 1 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 7 0 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 4 2 0 2 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_287 : contrib (h2Exp 1) (S6.mk 5 6 6 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_288 : contrib (h2Exp 1) (S6.mk 5 6 6 5 6 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_289 : contrib (h2Exp 1) (S6.mk 5 6 8 5 2 2) 0 = [(S6.mk 1 3 2 5 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 5 0 3 1 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 2 2 4 0 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_290 : contrib (h2Exp 1) (S6.mk 5 6 12 5 0 0) 0 = [(S6.mk 1 6 1 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_291 : contrib (h2Exp 1) (S6.mk 5 7 7 3 5 1) 0 = [(S6.mk 1 4 1 3 4 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 3 1 2 3 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_292 : contrib (h2Exp 1) (S6.mk 5 7 9 3 1 3) 0 = [(S6.mk 1 4 3 3 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 6 1 1 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 4 0 2 0 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_293 : contrib (h2Exp 1) (S6.mk 5 8 6 1 2 6) 0 = [(S6.mk 1 5 0 1 1 5, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 4 0 0 0 5, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_294 : contrib (h2Exp 1) (S6.mk 5 8 6 1 8 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_295 : contrib (h2Exp 1) (S6.mk 5 8 6 7 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_296 : contrib (h2Exp 1) (S6.mk 5 8 8 1 4 2) 0 = [(S6.mk 1 5 2 1 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 4 2 0 2 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_297 : contrib (h2Exp 1) (S6.mk 5 8 12 1 2 0) 0 = [(S6.mk 1 8 1 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 7 1 0 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_298 : contrib (h2Exp 1) (S6.mk 5 9 7 5 1 1) 0 = [(S6.mk 1 6 1 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_299 : contrib (h2Exp 1) (S6.mk 5 10 6 3 4 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_300 : contrib (h2Exp 1) (S6.mk 5 10 8 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_301 : contrib (h2Exp 1) (S6.mk 5 11 7 1 3 1) 0 = [(S6.mk 1 8 1 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 7 1 0 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_302 : contrib (h2Exp 1) (S6.mk 5 14 6 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_303 : contrib (h2Exp 1) (S6.mk 6 0 7 0 4 11) 0 = [] := by rfl
lemma contrib_h2Exp1_0_304 : contrib (h2Exp 1) (S6.mk 6 0 7 0 10 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_305 : contrib (h2Exp 1) (S6.mk 6 0 7 6 4 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_306 : contrib (h2Exp 1) (S6.mk 6 0 9 0 0 13) 0 = [] := by rfl
lemma contrib_h2Exp1_0_307 : contrib (h2Exp 1) (S6.mk 6 0 9 0 6 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_308 : contrib (h2Exp 1) (S6.mk 6 0 9 0 12 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_309 : contrib (h2Exp 1) (S6.mk 6 0 9 6 0 7) 0 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_310 : contrib (h2Exp 1) (S6.mk 6 0 9 6 6 1) 0 = [(S6.mk 1 0 1 5 6 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_311 : contrib (h2Exp 1) (S6.mk 6 0 9 12 0 1) 0 = [(S6.mk 1 0 1 11 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_312 : contrib (h2Exp 1) (S6.mk 6 0 11 0 2 9) 0 = [(S6.mk 2 0 0 0 2 9, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_313 : contrib (h2Exp 1) (S6.mk 6 0 11 0 8 3) 0 = [(S6.mk 2 0 0 0 8 3, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_314 : contrib (h2Exp 1) (S6.mk 6 0 11 6 2 3) 0 = [(S6.mk 1 0 3 5 2 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 0 0 6 2 3, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 0 0 4 2 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_315 : contrib (h2Exp 1) (S6.mk 6 0 13 0 4 5) 0 = [(S6.mk 2 0 2 0 4 5, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_316 : contrib (h2Exp 1) (S6.mk 6 0 15 0 0 7) 0 = [(S6.mk 2 0 4 0 0 7, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_317 : contrib (h2Exp 1) (S6.mk 6 0 15 0 6 1) 0 = [(S6.mk 2 0 4 0 6 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_318 : contrib (h2Exp 1) (S6.mk 6 0 15 6 0 1) 0 = [(S6.mk 1 0 7 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 0 4 6 0 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 0 1 5 0 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_319 : contrib (h2Exp 1) (S6.mk 6 0 17 0 2 3) 0 = [(S6.mk 2 0 6 0 2 3, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_320 : contrib (h2Exp 1) (S6.mk 6 0 21 0 0 1) 0 = [(S6.mk 2 0 10 0 0 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_321 : contrib (h2Exp 1) (S6.mk 6 1 6 4 7 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_322 : contrib (h2Exp 1) (S6.mk 6 1 8 4 3 6) 0 = [(S6.mk 1 1 0 3 3 5, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 0 0 2 2 5, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_323 : contrib (h2Exp 1) (S6.mk 6 1 8 4 9 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_324 : contrib (h2Exp 1) (S6.mk 6 1 8 10 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_325 : contrib (h2Exp 1) (S6.mk 6 1 10 4 5 2) 0 = [(S6.mk 1 1 2 3 5 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 0 2 2 4 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_326 : contrib (h2Exp 1) (S6.mk 6 1 12 4 1 4) 0 = [(S6.mk 1 1 4 3 1 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 1 1 4 1 4, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 0 4 2 0 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 5 0 1 3 0 4, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 1 1 2 1 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_327 : contrib (h2Exp 1) (S6.mk 6 1 14 4 3 0) 0 = [(S6.mk 2 1 3 4 3 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 0 3 3 2 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_328 : contrib (h2Exp 1) (S6.mk 6 2 9 2 2 7) 0 = [(S6.mk 1 2 1 1 2 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 1 1 0 1 6, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_329 : contrib (h2Exp 1) (S6.mk 6 2 9 2 8 1) 0 = [(S6.mk 1 2 1 1 8 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 1 1 0 7 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_330 : contrib (h2Exp 1) (S6.mk 6 2 9 8 2 1) 0 = [(S6.mk 1 2 1 7 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 1 1 6 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_331 : contrib (h2Exp 1) (S6.mk 6 2 15 2 2 1) 0 = [(S6.mk 1 2 7 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 2 4 2 2 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 7 0 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 5 1 4 1 1 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 2 1 1 2 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_332 : contrib (h2Exp 1) (S6.mk 6 3 10 0 1 8) 0 = [(S6.mk 2 0 4 0 0 7, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_333 : contrib (h2Exp 1) (S6.mk 6 3 10 6 1 2) 0 = [(S6.mk 1 3 2 5 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 0 4 6 0 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 2 4 0 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 7 0 1 5 0 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_334 : contrib (h2Exp 1) (S6.mk 6 3 16 0 1 2) 0 = [(S6.mk 2 0 10 0 0 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 3 5 0 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_335 : contrib (h2Exp 1) (S6.mk 6 4 11 4 0 3) 0 = [(S6.mk 1 4 3 3 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 4 0 4 0 3, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 4 0 2 0 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_336 : contrib (h2Exp 1) (S6.mk 6 5 8 2 1 6) 0 = [(S6.mk 1 5 0 1 1 5, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 2 2 2 0 5, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 4 0 0 0 5, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_337 : contrib (h2Exp 1) (S6.mk 6 5 8 8 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_338 : contrib (h2Exp 1) (S6.mk 6 5 14 2 1 0) 0 = [(S6.mk 2 5 3 2 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 4 3 1 0 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_339 : contrib (h2Exp 1) (S6.mk 6 6 9 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_340 : contrib (h2Exp 1) (S6.mk 6 6 9 6 0 1) 0 = [(S6.mk 1 6 1 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_341 : contrib (h2Exp 1) (S6.mk 6 8 9 2 2 1) 0 = [(S6.mk 1 8 1 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 5 3 2 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 7 1 0 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 5 4 3 1 0 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_342 : contrib (h2Exp 1) (S6.mk 7 0 6 1 6 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_343 : contrib (h2Exp 1) (S6.mk 7 0 6 1 12 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_344 : contrib (h2Exp 1) (S6.mk 7 0 6 7 6 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_345 : contrib (h2Exp 1) (S6.mk 7 0 8 1 2 10) 0 = [(S6.mk 2 0 0 0 2 9, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_346 : contrib (h2Exp 1) (S6.mk 7 0 8 1 8 4) 0 = [(S6.mk 2 0 0 0 8 3, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_347 : contrib (h2Exp 1) (S6.mk 7 0 8 7 2 4) 0 = [(S6.mk 2 0 0 6 2 3, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_348 : contrib (h2Exp 1) (S6.mk 7 0 10 1 4 6) 0 = [(S6.mk 2 0 2 0 4 5, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_349 : contrib (h2Exp 1) (S6.mk 7 0 10 1 10 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_350 : contrib (h2Exp 1) (S6.mk 7 0 10 7 4 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_351 : contrib (h2Exp 1) (S6.mk 7 0 12 1 0 8) 0 = [(S6.mk 2 0 4 0 0 7, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 1 1 0 8, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_352 : contrib (h2Exp 1) (S6.mk 7 0 12 1 6 2) 0 = [(S6.mk 2 0 4 0 6 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 1 1 6 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_353 : contrib (h2Exp 1) (S6.mk 7 0 12 7 0 2) 0 = [(S6.mk 2 0 4 6 0 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 1 7 0 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 0 1 5 0 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_354 : contrib (h2Exp 1) (S6.mk 7 0 14 1 2 4) 0 = [(S6.mk 2 0 6 0 2 3, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 3 1 2 4, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 8 0 0 0 2 3, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_355 : contrib (h2Exp 1) (S6.mk 7 0 16 1 4 0) 0 = [(S6.mk 3 0 5 1 4 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_356 : contrib (h2Exp 1) (S6.mk 7 1 9 5 1 5) 0 = [(S6.mk 2 1 1 4 1 4, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 5 0 1 3 0 4, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_357 : contrib (h2Exp 1) (S6.mk 7 1 11 5 3 1) 0 = [(S6.mk 2 1 3 4 3 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 1 0 5 3 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 0 3 3 2 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 0 4 2 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_358 : contrib (h2Exp 1) (S6.mk 7 2 6 3 2 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_359 : contrib (h2Exp 1) (S6.mk 7 2 6 3 8 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_360 : contrib (h2Exp 1) (S6.mk 7 2 6 9 2 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_361 : contrib (h2Exp 1) (S6.mk 7 2 8 3 4 4) 0 = [(S6.mk 2 2 0 2 4 3, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 5 1 0 1 3 3, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_362 : contrib (h2Exp 1) (S6.mk 7 2 10 3 6 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_363 : contrib (h2Exp 1) (S6.mk 7 2 12 3 2 2) 0 = [(S6.mk 2 2 4 2 2 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 2 1 3 2 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 1 4 1 1 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 1 1 2 1 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 2 1 1 2 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_364 : contrib (h2Exp 1) (S6.mk 7 3 7 1 1 9) 0 = [(S6.mk 3 0 1 1 0 8, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_365 : contrib (h2Exp 1) (S6.mk 7 3 9 1 3 5) 0 = [(S6.mk 2 3 1 0 3 4, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 3 1 2 4, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 0 0 2 3, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_366 : contrib (h2Exp 1) (S6.mk 7 3 11 1 5 1) 0 = [(S6.mk 2 3 3 0 5 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 5 1 4 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 0 1 5 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 2 0 0 4 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_367 : contrib (h2Exp 1) (S6.mk 7 3 13 1 1 3) 0 = [(S6.mk 2 3 5 0 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 0 7 1 0 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 2 1 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 2 2 0 0 3, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 8 0 4 0 0 1, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_368 : contrib (h2Exp 1) (S6.mk 7 4 6 5 4 2) 0 = [(S6.mk 3 1 0 5 3 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 0 0 4 2 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_369 : contrib (h2Exp 1) (S6.mk 7 4 10 5 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_370 : contrib (h2Exp 1) (S6.mk 7 5 11 3 1 1) 0 = [(S6.mk 2 5 3 2 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 2 5 3 0 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 5 0 3 1 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 4 3 1 0 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 4 0 2 0 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_371 : contrib (h2Exp 1) (S6.mk 7 6 6 1 6 2) 0 = [(S6.mk 3 3 0 1 5 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 0 0 4 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_372 : contrib (h2Exp 1) (S6.mk 7 6 8 1 2 4) 0 = [(S6.mk 2 6 0 0 2 3, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 3 2 1 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 2 0 0 3, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_373 : contrib (h2Exp 1) (S6.mk 8 0 7 2 4 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_374 : contrib (h2Exp 1) (S6.mk 8 0 7 2 10 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_375 : contrib (h2Exp 1) (S6.mk 8 0 7 8 4 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_376 : contrib (h2Exp 1) (S6.mk 8 1 6 6 1 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_377 : contrib (h2Exp 1) (S6.mk 8 1 6 6 7 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_378 : contrib (h2Exp 1) (S6.mk 8 1 6 12 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_379 : contrib (h2Exp 1) (S6.mk 8 1 8 6 3 2) 0 = [(S6.mk 3 1 0 5 3 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 0 4 2 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_380 : contrib (h2Exp 1) (S6.mk 8 1 12 6 1 0) 0 = [(S6.mk 4 1 1 6 1 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 0 1 5 0 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_381 : contrib (h2Exp 1) (S6.mk 8 3 6 2 3 6) 0 = [(S6.mk 4 0 0 2 2 5, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_382 : contrib (h2Exp 1) (S6.mk 8 3 6 2 9 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_383 : contrib (h2Exp 1) (S6.mk 8 3 6 8 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_384 : contrib (h2Exp 1) (S6.mk 8 5 6 4 5 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_385 : contrib (h2Exp 1) (S6.mk 8 5 8 4 1 2) 0 = [(S6.mk 3 5 0 3 1 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 2 2 4 0 1, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 4 0 2 0 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_386 : contrib (h2Exp 1) (S6.mk 10 0 7 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_387 : contrib (h2Exp 1) (S6.mk 10 0 9 4 0 5) 0 = [(S6.mk 5 0 1 3 0 4, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_388 : contrib (h2Exp 1) (S6.mk 10 0 11 4 2 1) 0 = [(S6.mk 5 0 3 3 2 0, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 0 4 2 1, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_389 : contrib (h2Exp 1) (S6.mk 10 1 6 2 1 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_390 : contrib (h2Exp 1) (S6.mk 10 1 6 2 7 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_391 : contrib (h2Exp 1) (S6.mk 10 1 6 8 1 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_392 : contrib (h2Exp 1) (S6.mk 10 1 8 2 3 4) 0 = [(S6.mk 5 1 0 1 3 3, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 8 0 0 0 2 3, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_393 : contrib (h2Exp 1) (S6.mk 10 1 10 2 5 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_394 : contrib (h2Exp 1) (S6.mk 10 1 12 2 1 2) 0 = [(S6.mk 5 1 4 1 1 1, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 1 1 2 1 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 8 0 4 0 0 1, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 9 0 1 1 0 2, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 10 1 1 0 1 0, 10, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_395 : contrib (h2Exp 1) (S6.mk 10 2 7 0 0 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_396 : contrib (h2Exp 1) (S6.mk 10 2 7 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_397 : contrib (h2Exp 1) (S6.mk 10 2 7 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_398 : contrib (h2Exp 1) (S6.mk 10 2 9 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_399 : contrib (h2Exp 1) (S6.mk 10 2 11 0 4 1) 0 = [(S6.mk 6 2 0 0 4 1, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_400 : contrib (h2Exp 1) (S6.mk 10 3 6 4 3 2) 0 = [(S6.mk 6 0 0 4 2 1, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_401 : contrib (h2Exp 1) (S6.mk 10 3 10 4 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_402 : contrib (h2Exp 1) (S6.mk 10 4 7 2 2 3) 0 = [(S6.mk 6 1 1 2 1 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 9 0 1 1 0 2, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_403 : contrib (h2Exp 1) (S6.mk 10 4 11 2 0 1) 0 = [(S6.mk 5 4 3 1 0 0, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 4 0 2 0 1, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_404 : contrib (h2Exp 1) (S6.mk 10 5 6 0 5 2) 0 = [(S6.mk 6 2 0 0 4 1, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_405 : contrib (h2Exp 1) (S6.mk 10 5 8 0 1 4) 0 = [(S6.mk 6 2 2 0 0 3, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_406 : contrib (h2Exp 1) (S6.mk 10 5 10 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_407 : contrib (h2Exp 1) (S6.mk 10 7 6 2 1 2) 0 = [(S6.mk 6 4 0 2 0 1, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_408 : contrib (h2Exp 1) (S6.mk 10 8 7 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_409 : contrib (h2Exp 1) (S6.mk 11 0 6 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_410 : contrib (h2Exp 1) (S6.mk 11 0 6 5 6 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_411 : contrib (h2Exp 1) (S6.mk 11 0 6 11 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_412 : contrib (h2Exp 1) (S6.mk 11 1 7 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_413 : contrib (h2Exp 1) (S6.mk 11 1 9 3 1 3) 0 = [(S6.mk 6 1 1 2 1 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 9 0 1 1 0 2, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_414 : contrib (h2Exp 1) (S6.mk 11 2 6 1 2 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_415 : contrib (h2Exp 1) (S6.mk 11 2 6 1 8 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_416 : contrib (h2Exp 1) (S6.mk 11 2 6 7 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_417 : contrib (h2Exp 1) (S6.mk 11 2 8 1 4 2) 0 = [(S6.mk 6 2 0 0 4 1, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_418 : contrib (h2Exp 1) (S6.mk 11 2 10 1 0 4) 0 = [(S6.mk 6 2 2 0 0 3, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_419 : contrib (h2Exp 1) (S6.mk 11 2 12 1 2 0) 0 = [(S6.mk 7 2 1 1 2 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 10 1 1 0 1 0, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_420 : contrib (h2Exp 1) (S6.mk 11 3 7 5 1 1) 0 = [(S6.mk 7 0 1 5 0 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_421 : contrib (h2Exp 1) (S6.mk 11 4 8 3 0 2) 0 = [(S6.mk 6 4 0 2 0 1, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_422 : contrib (h2Exp 1) (S6.mk 11 5 7 1 3 1) 0 = [(S6.mk 7 2 1 1 2 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 10 1 1 0 1 0, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_423 : contrib (h2Exp 1) (S6.mk 11 6 6 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_424 : contrib (h2Exp 1) (S6.mk 11 8 6 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_425 : contrib (h2Exp 1) (S6.mk 12 0 1 0 4 11) 0 = [] := by rfl
lemma contrib_h2Exp1_0_426 : contrib (h2Exp 1) (S6.mk 12 0 1 0 10 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_427 : contrib (h2Exp 1) (S6.mk 12 0 1 6 4 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_428 : contrib (h2Exp 1) (S6.mk 12 0 3 0 0 13) 0 = [] := by rfl
lemma contrib_h2Exp1_0_429 : contrib (h2Exp 1) (S6.mk 12 0 3 0 6 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_430 : contrib (h2Exp 1) (S6.mk 12 0 3 0 12 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_431 : contrib (h2Exp 1) (S6.mk 12 0 3 6 0 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_432 : contrib (h2Exp 1) (S6.mk 12 0 3 6 6 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_433 : contrib (h2Exp 1) (S6.mk 12 0 3 12 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_434 : contrib (h2Exp 1) (S6.mk 12 0 5 0 2 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_435 : contrib (h2Exp 1) (S6.mk 12 0 5 0 8 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_436 : contrib (h2Exp 1) (S6.mk 12 0 5 6 2 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_437 : contrib (h2Exp 1) (S6.mk 12 0 7 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_438 : contrib (h2Exp 1) (S6.mk 12 0 9 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_439 : contrib (h2Exp 1) (S6.mk 12 0 9 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_440 : contrib (h2Exp 1) (S6.mk 12 0 9 6 0 1) 0 = [(S6.mk 7 0 1 5 0 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_441 : contrib (h2Exp 1) (S6.mk 12 0 11 0 2 3) 0 = [(S6.mk 8 0 0 0 2 3, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_442 : contrib (h2Exp 1) (S6.mk 12 0 15 0 0 1) 0 = [(S6.mk 8 0 4 0 0 1, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_443 : contrib (h2Exp 1) (S6.mk 12 1 0 4 1 10) 0 = [] := by rfl
lemma contrib_h2Exp1_0_444 : contrib (h2Exp 1) (S6.mk 12 1 0 4 7 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_445 : contrib (h2Exp 1) (S6.mk 12 1 2 4 3 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_446 : contrib (h2Exp 1) (S6.mk 12 1 2 4 9 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_447 : contrib (h2Exp 1) (S6.mk 12 1 2 10 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_448 : contrib (h2Exp 1) (S6.mk 12 1 4 4 5 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_449 : contrib (h2Exp 1) (S6.mk 12 1 6 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_450 : contrib (h2Exp 1) (S6.mk 12 1 8 4 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_451 : contrib (h2Exp 1) (S6.mk 12 2 1 2 0 11) 0 = [] := by rfl
lemma contrib_h2Exp1_0_452 : contrib (h2Exp 1) (S6.mk 12 2 3 2 2 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_453 : contrib (h2Exp 1) (S6.mk 12 2 3 2 8 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_454 : contrib (h2Exp 1) (S6.mk 12 2 3 8 2 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_455 : contrib (h2Exp 1) (S6.mk 12 2 5 2 4 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_456 : contrib (h2Exp 1) (S6.mk 12 2 9 2 2 1) 0 = [(S6.mk 7 2 1 1 2 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 10 1 1 0 1 0, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_457 : contrib (h2Exp 1) (S6.mk 12 3 0 0 3 10) 0 = [] := by rfl
lemma contrib_h2Exp1_0_458 : contrib (h2Exp 1) (S6.mk 12 3 0 0 9 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_459 : contrib (h2Exp 1) (S6.mk 12 3 0 6 3 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_460 : contrib (h2Exp 1) (S6.mk 12 3 2 0 5 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_461 : contrib (h2Exp 1) (S6.mk 12 3 2 0 11 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_462 : contrib (h2Exp 1) (S6.mk 12 3 2 6 5 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_463 : contrib (h2Exp 1) (S6.mk 12 3 4 0 1 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_464 : contrib (h2Exp 1) (S6.mk 12 3 4 0 7 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_465 : contrib (h2Exp 1) (S6.mk 12 3 4 6 1 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_466 : contrib (h2Exp 1) (S6.mk 12 3 6 0 3 4) 0 = [(S6.mk 8 0 0 0 2 3, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_467 : contrib (h2Exp 1) (S6.mk 12 3 8 0 5 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_468 : contrib (h2Exp 1) (S6.mk 12 3 10 0 1 2) 0 = [(S6.mk 8 0 4 0 0 1, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_469 : contrib (h2Exp 1) (S6.mk 12 4 1 4 2 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_470 : contrib (h2Exp 1) (S6.mk 12 4 3 4 4 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_471 : contrib (h2Exp 1) (S6.mk 12 4 5 4 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_472 : contrib (h2Exp 1) (S6.mk 12 5 0 2 5 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_473 : contrib (h2Exp 1) (S6.mk 12 5 2 2 1 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_474 : contrib (h2Exp 1) (S6.mk 12 5 2 2 7 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_475 : contrib (h2Exp 1) (S6.mk 12 5 2 8 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_476 : contrib (h2Exp 1) (S6.mk 12 5 4 2 3 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_477 : contrib (h2Exp 1) (S6.mk 12 5 8 2 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_478 : contrib (h2Exp 1) (S6.mk 12 6 1 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_479 : contrib (h2Exp 1) (S6.mk 12 6 3 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_480 : contrib (h2Exp 1) (S6.mk 12 6 3 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_481 : contrib (h2Exp 1) (S6.mk 12 6 3 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_482 : contrib (h2Exp 1) (S6.mk 12 6 5 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_483 : contrib (h2Exp 1) (S6.mk 12 6 9 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_484 : contrib (h2Exp 1) (S6.mk 12 7 0 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_485 : contrib (h2Exp 1) (S6.mk 12 7 2 4 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_486 : contrib (h2Exp 1) (S6.mk 12 8 1 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_487 : contrib (h2Exp 1) (S6.mk 12 8 3 2 2 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_488 : contrib (h2Exp 1) (S6.mk 12 9 0 0 3 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_489 : contrib (h2Exp 1) (S6.mk 12 9 2 0 5 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_490 : contrib (h2Exp 1) (S6.mk 12 9 4 0 1 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_491 : contrib (h2Exp 1) (S6.mk 12 11 2 2 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_492 : contrib (h2Exp 1) (S6.mk 12 12 3 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_493 : contrib (h2Exp 1) (S6.mk 13 0 0 1 6 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_494 : contrib (h2Exp 1) (S6.mk 13 0 0 1 12 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_495 : contrib (h2Exp 1) (S6.mk 13 0 0 7 0 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_496 : contrib (h2Exp 1) (S6.mk 13 0 0 7 6 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_497 : contrib (h2Exp 1) (S6.mk 13 0 2 1 2 10) 0 = [] := by rfl
lemma contrib_h2Exp1_0_498 : contrib (h2Exp 1) (S6.mk 13 0 2 1 8 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_499 : contrib (h2Exp 1) (S6.mk 13 0 2 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_500 : contrib (h2Exp 1) (S6.mk 13 0 4 1 4 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_501 : contrib (h2Exp 1) (S6.mk 13 0 4 1 10 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_502 : contrib (h2Exp 1) (S6.mk 13 0 4 7 4 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_503 : contrib (h2Exp 1) (S6.mk 13 0 6 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_504 : contrib (h2Exp 1) (S6.mk 13 0 6 1 6 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_505 : contrib (h2Exp 1) (S6.mk 13 0 6 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_506 : contrib (h2Exp 1) (S6.mk 13 0 8 1 2 4) 0 = [(S6.mk 8 0 0 0 2 3, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_507 : contrib (h2Exp 1) (S6.mk 13 0 10 1 4 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_508 : contrib (h2Exp 1) (S6.mk 13 0 12 1 0 2) 0 = [(S6.mk 8 0 4 0 0 1, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 9 0 1 1 0 2, 9, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_509 : contrib (h2Exp 1) (S6.mk 13 1 1 5 5 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_510 : contrib (h2Exp 1) (S6.mk 13 1 3 5 1 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_511 : contrib (h2Exp 1) (S6.mk 13 1 5 5 3 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_512 : contrib (h2Exp 1) (S6.mk 13 2 0 3 2 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_513 : contrib (h2Exp 1) (S6.mk 13 2 0 3 8 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_514 : contrib (h2Exp 1) (S6.mk 13 2 0 9 2 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_515 : contrib (h2Exp 1) (S6.mk 13 2 2 3 4 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_516 : contrib (h2Exp 1) (S6.mk 13 2 4 3 0 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_517 : contrib (h2Exp 1) (S6.mk 13 2 4 3 6 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_518 : contrib (h2Exp 1) (S6.mk 13 2 4 9 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_519 : contrib (h2Exp 1) (S6.mk 13 2 6 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_520 : contrib (h2Exp 1) (S6.mk 13 2 10 3 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_521 : contrib (h2Exp 1) (S6.mk 13 3 1 1 1 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_522 : contrib (h2Exp 1) (S6.mk 13 3 1 1 7 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_523 : contrib (h2Exp 1) (S6.mk 13 3 1 7 1 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_524 : contrib (h2Exp 1) (S6.mk 13 3 3 1 3 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_525 : contrib (h2Exp 1) (S6.mk 13 3 5 1 5 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_526 : contrib (h2Exp 1) (S6.mk 13 3 7 1 1 3) 0 = [(S6.mk 9 0 1 1 0 2, 9, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_527 : contrib (h2Exp 1) (S6.mk 13 4 0 5 4 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_528 : contrib (h2Exp 1) (S6.mk 13 4 2 5 0 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_529 : contrib (h2Exp 1) (S6.mk 13 4 4 5 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_530 : contrib (h2Exp 1) (S6.mk 13 5 1 3 3 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_531 : contrib (h2Exp 1) (S6.mk 13 5 5 3 1 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_532 : contrib (h2Exp 1) (S6.mk 13 6 0 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_533 : contrib (h2Exp 1) (S6.mk 13 6 0 1 6 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_534 : contrib (h2Exp 1) (S6.mk 13 6 0 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_535 : contrib (h2Exp 1) (S6.mk 13 6 2 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_536 : contrib (h2Exp 1) (S6.mk 13 6 4 1 4 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_537 : contrib (h2Exp 1) (S6.mk 13 6 6 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_538 : contrib (h2Exp 1) (S6.mk 13 8 0 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_539 : contrib (h2Exp 1) (S6.mk 13 8 4 3 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_540 : contrib (h2Exp 1) (S6.mk 13 9 1 1 1 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_541 : contrib (h2Exp 1) (S6.mk 13 12 0 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_542 : contrib (h2Exp 1) (S6.mk 14 0 1 2 4 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_543 : contrib (h2Exp 1) (S6.mk 14 0 1 2 10 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_544 : contrib (h2Exp 1) (S6.mk 14 0 1 8 4 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_545 : contrib (h2Exp 1) (S6.mk 14 0 3 2 0 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_546 : contrib (h2Exp 1) (S6.mk 14 0 3 2 6 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_547 : contrib (h2Exp 1) (S6.mk 14 0 3 8 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_548 : contrib (h2Exp 1) (S6.mk 14 0 5 2 2 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_549 : contrib (h2Exp 1) (S6.mk 14 0 7 2 4 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_550 : contrib (h2Exp 1) (S6.mk 14 0 9 2 0 3) 0 = [(S6.mk 9 0 1 1 0 2, 9, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_551 : contrib (h2Exp 1) (S6.mk 14 1 0 0 1 12) 0 = [] := by rfl
lemma contrib_h2Exp1_0_552 : contrib (h2Exp 1) (S6.mk 14 1 0 0 7 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_553 : contrib (h2Exp 1) (S6.mk 14 1 0 0 13 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_554 : contrib (h2Exp 1) (S6.mk 14 1 0 6 1 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_555 : contrib (h2Exp 1) (S6.mk 14 1 0 6 7 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_556 : contrib (h2Exp 1) (S6.mk 14 1 0 12 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_557 : contrib (h2Exp 1) (S6.mk 14 1 2 0 3 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_558 : contrib (h2Exp 1) (S6.mk 14 1 2 0 9 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_559 : contrib (h2Exp 1) (S6.mk 14 1 2 6 3 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_560 : contrib (h2Exp 1) (S6.mk 14 1 4 0 5 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_561 : contrib (h2Exp 1) (S6.mk 14 1 6 0 1 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_562 : contrib (h2Exp 1) (S6.mk 14 1 6 0 7 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_563 : contrib (h2Exp 1) (S6.mk 14 1 6 6 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_564 : contrib (h2Exp 1) (S6.mk 14 1 8 0 3 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_565 : contrib (h2Exp 1) (S6.mk 14 1 12 0 1 0) 0 = [(S6.mk 10 1 1 0 1 0, 10, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_566 : contrib (h2Exp 1) (S6.mk 14 2 1 4 0 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_567 : contrib (h2Exp 1) (S6.mk 14 2 1 4 6 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_568 : contrib (h2Exp 1) (S6.mk 14 2 1 10 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_569 : contrib (h2Exp 1) (S6.mk 14 2 3 4 2 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_570 : contrib (h2Exp 1) (S6.mk 14 2 7 4 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_571 : contrib (h2Exp 1) (S6.mk 14 3 0 2 3 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_572 : contrib (h2Exp 1) (S6.mk 14 3 0 2 9 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_573 : contrib (h2Exp 1) (S6.mk 14 3 0 8 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_574 : contrib (h2Exp 1) (S6.mk 14 3 2 2 5 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_575 : contrib (h2Exp 1) (S6.mk 14 3 4 2 1 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_576 : contrib (h2Exp 1) (S6.mk 14 3 6 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_577 : contrib (h2Exp 1) (S6.mk 14 4 1 0 2 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_578 : contrib (h2Exp 1) (S6.mk 14 4 1 0 8 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_579 : contrib (h2Exp 1) (S6.mk 14 4 1 6 2 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_580 : contrib (h2Exp 1) (S6.mk 14 4 3 0 4 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_581 : contrib (h2Exp 1) (S6.mk 14 4 5 0 0 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_582 : contrib (h2Exp 1) (S6.mk 14 4 7 0 2 1) 0 = [(S6.mk 10 1 1 0 1 0, 10, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_583 : contrib (h2Exp 1) (S6.mk 14 5 0 4 5 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_584 : contrib (h2Exp 1) (S6.mk 14 5 2 4 1 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_585 : contrib (h2Exp 1) (S6.mk 14 6 1 2 4 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_586 : contrib (h2Exp 1) (S6.mk 14 6 3 2 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_587 : contrib (h2Exp 1) (S6.mk 14 7 0 0 1 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_588 : contrib (h2Exp 1) (S6.mk 14 7 0 0 7 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_589 : contrib (h2Exp 1) (S6.mk 14 7 0 6 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_590 : contrib (h2Exp 1) (S6.mk 14 7 2 0 3 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_591 : contrib (h2Exp 1) (S6.mk 14 7 6 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_592 : contrib (h2Exp 1) (S6.mk 14 8 1 4 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_593 : contrib (h2Exp 1) (S6.mk 14 9 0 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_594 : contrib (h2Exp 1) (S6.mk 14 10 1 0 2 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_595 : contrib (h2Exp 1) (S6.mk 14 13 0 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_596 : contrib (h2Exp 1) (S6.mk 15 0 0 3 0 10) 0 = [] := by rfl
lemma contrib_h2Exp1_0_597 : contrib (h2Exp 1) (S6.mk 15 0 0 3 6 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_598 : contrib (h2Exp 1) (S6.mk 15 0 2 3 2 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_599 : contrib (h2Exp 1) (S6.mk 15 0 2 3 8 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_600 : contrib (h2Exp 1) (S6.mk 15 0 2 9 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_601 : contrib (h2Exp 1) (S6.mk 15 0 4 3 4 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_602 : contrib (h2Exp 1) (S6.mk 15 0 6 3 0 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_603 : contrib (h2Exp 1) (S6.mk 15 0 8 3 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_604 : contrib (h2Exp 1) (S6.mk 15 1 1 1 5 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_605 : contrib (h2Exp 1) (S6.mk 15 1 3 1 1 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_606 : contrib (h2Exp 1) (S6.mk 15 1 3 1 7 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_607 : contrib (h2Exp 1) (S6.mk 15 1 3 7 1 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_608 : contrib (h2Exp 1) (S6.mk 15 1 5 1 3 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_609 : contrib (h2Exp 1) (S6.mk 15 1 9 1 1 1) 0 = [(S6.mk 10 1 1 0 1 0, 10, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp1_0_610 : contrib (h2Exp 1) (S6.mk 15 2 0 5 2 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_611 : contrib (h2Exp 1) (S6.mk 15 2 2 5 4 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_612 : contrib (h2Exp 1) (S6.mk 15 2 4 5 0 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_613 : contrib (h2Exp 1) (S6.mk 15 3 1 3 1 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_614 : contrib (h2Exp 1) (S6.mk 15 3 3 3 3 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_615 : contrib (h2Exp 1) (S6.mk 15 4 0 1 4 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_616 : contrib (h2Exp 1) (S6.mk 15 4 2 1 0 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_617 : contrib (h2Exp 1) (S6.mk 15 4 2 1 6 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_618 : contrib (h2Exp 1) (S6.mk 15 4 2 7 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_619 : contrib (h2Exp 1) (S6.mk 15 4 4 1 2 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_620 : contrib (h2Exp 1) (S6.mk 15 4 8 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_621 : contrib (h2Exp 1) (S6.mk 15 6 0 3 0 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_622 : contrib (h2Exp 1) (S6.mk 15 6 2 3 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_623 : contrib (h2Exp 1) (S6.mk 15 7 3 1 1 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_624 : contrib (h2Exp 1) (S6.mk 15 10 2 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_625 : contrib (h2Exp 1) (S6.mk 16 0 1 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_626 : contrib (h2Exp 1) (S6.mk 16 0 3 4 0 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_627 : contrib (h2Exp 1) (S6.mk 16 0 5 4 2 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_628 : contrib (h2Exp 1) (S6.mk 16 1 0 2 1 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_629 : contrib (h2Exp 1) (S6.mk 16 1 0 2 7 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_630 : contrib (h2Exp 1) (S6.mk 16 1 0 8 1 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_631 : contrib (h2Exp 1) (S6.mk 16 1 2 2 3 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_632 : contrib (h2Exp 1) (S6.mk 16 1 4 2 5 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_633 : contrib (h2Exp 1) (S6.mk 16 1 6 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_634 : contrib (h2Exp 1) (S6.mk 16 2 1 0 0 9) 0 = [] := by rfl
lemma contrib_h2Exp1_0_635 : contrib (h2Exp 1) (S6.mk 16 2 1 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_636 : contrib (h2Exp 1) (S6.mk 16 2 1 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_637 : contrib (h2Exp 1) (S6.mk 16 2 3 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_638 : contrib (h2Exp 1) (S6.mk 16 2 5 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_639 : contrib (h2Exp 1) (S6.mk 16 2 7 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_640 : contrib (h2Exp 1) (S6.mk 16 3 0 4 3 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_641 : contrib (h2Exp 1) (S6.mk 16 3 4 4 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_642 : contrib (h2Exp 1) (S6.mk 16 4 1 2 2 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_643 : contrib (h2Exp 1) (S6.mk 16 4 5 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_644 : contrib (h2Exp 1) (S6.mk 16 5 0 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_645 : contrib (h2Exp 1) (S6.mk 16 5 2 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_646 : contrib (h2Exp 1) (S6.mk 16 5 4 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_647 : contrib (h2Exp 1) (S6.mk 16 7 0 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_648 : contrib (h2Exp 1) (S6.mk 16 8 1 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_649 : contrib (h2Exp 1) (S6.mk 17 0 0 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_650 : contrib (h2Exp 1) (S6.mk 17 0 0 5 6 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_651 : contrib (h2Exp 1) (S6.mk 17 0 0 11 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_652 : contrib (h2Exp 1) (S6.mk 17 0 2 5 2 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_653 : contrib (h2Exp 1) (S6.mk 17 0 6 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_654 : contrib (h2Exp 1) (S6.mk 17 1 1 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_655 : contrib (h2Exp 1) (S6.mk 17 1 3 3 1 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_656 : contrib (h2Exp 1) (S6.mk 17 2 0 1 2 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_657 : contrib (h2Exp 1) (S6.mk 17 2 0 1 8 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_658 : contrib (h2Exp 1) (S6.mk 17 2 0 7 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_659 : contrib (h2Exp 1) (S6.mk 17 2 2 1 4 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_660 : contrib (h2Exp 1) (S6.mk 17 2 4 1 0 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_661 : contrib (h2Exp 1) (S6.mk 17 2 6 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_662 : contrib (h2Exp 1) (S6.mk 17 3 1 5 1 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_663 : contrib (h2Exp 1) (S6.mk 17 4 0 3 4 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_664 : contrib (h2Exp 1) (S6.mk 17 4 2 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_665 : contrib (h2Exp 1) (S6.mk 17 5 1 1 3 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_666 : contrib (h2Exp 1) (S6.mk 17 6 0 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_667 : contrib (h2Exp 1) (S6.mk 17 8 0 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_668 : contrib (h2Exp 1) (S6.mk 18 0 1 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_669 : contrib (h2Exp 1) (S6.mk 18 0 3 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp1_0_670 : contrib (h2Exp 1) (S6.mk 18 0 3 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_671 : contrib (h2Exp 1) (S6.mk 18 0 3 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_672 : contrib (h2Exp 1) (S6.mk 18 0 5 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_673 : contrib (h2Exp 1) (S6.mk 18 0 9 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_674 : contrib (h2Exp 1) (S6.mk 18 1 0 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_675 : contrib (h2Exp 1) (S6.mk 18 1 2 4 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_676 : contrib (h2Exp 1) (S6.mk 18 2 1 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp1_0_677 : contrib (h2Exp 1) (S6.mk 18 2 3 2 2 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_678 : contrib (h2Exp 1) (S6.mk 18 3 0 0 3 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_679 : contrib (h2Exp 1) (S6.mk 18 3 2 0 5 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_680 : contrib (h2Exp 1) (S6.mk 18 3 4 0 1 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_681 : contrib (h2Exp 1) (S6.mk 18 5 2 2 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_682 : contrib (h2Exp 1) (S6.mk 18 6 3 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_683 : contrib (h2Exp 1) (S6.mk 19 0 0 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp1_0_684 : contrib (h2Exp 1) (S6.mk 19 0 0 1 6 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_685 : contrib (h2Exp 1) (S6.mk 19 0 0 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_686 : contrib (h2Exp 1) (S6.mk 19 0 2 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_687 : contrib (h2Exp 1) (S6.mk 19 0 4 1 4 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_688 : contrib (h2Exp 1) (S6.mk 19 0 6 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_689 : contrib (h2Exp 1) (S6.mk 19 2 0 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_690 : contrib (h2Exp 1) (S6.mk 19 2 4 3 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_691 : contrib (h2Exp 1) (S6.mk 19 3 1 1 1 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_692 : contrib (h2Exp 1) (S6.mk 19 6 0 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_693 : contrib (h2Exp 1) (S6.mk 20 0 1 2 4 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_694 : contrib (h2Exp 1) (S6.mk 20 0 3 2 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_695 : contrib (h2Exp 1) (S6.mk 20 1 0 0 1 6) 0 = [] := by rfl
lemma contrib_h2Exp1_0_696 : contrib (h2Exp 1) (S6.mk 20 1 0 0 7 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_697 : contrib (h2Exp 1) (S6.mk 20 1 0 6 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_698 : contrib (h2Exp 1) (S6.mk 20 1 2 0 3 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_699 : contrib (h2Exp 1) (S6.mk 20 1 6 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_700 : contrib (h2Exp 1) (S6.mk 20 2 1 4 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_701 : contrib (h2Exp 1) (S6.mk 20 3 0 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_702 : contrib (h2Exp 1) (S6.mk 20 4 1 0 2 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_703 : contrib (h2Exp 1) (S6.mk 20 7 0 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_704 : contrib (h2Exp 1) (S6.mk 21 0 0 3 0 4) 0 = [] := by rfl
lemma contrib_h2Exp1_0_705 : contrib (h2Exp 1) (S6.mk 21 0 2 3 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_706 : contrib (h2Exp 1) (S6.mk 21 1 3 1 1 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_707 : contrib (h2Exp 1) (S6.mk 21 4 2 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_708 : contrib (h2Exp 1) (S6.mk 22 1 0 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_709 : contrib (h2Exp 1) (S6.mk 22 2 1 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp1_0_710 : contrib (h2Exp 1) (S6.mk 23 0 0 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_711 : contrib (h2Exp 1) (S6.mk 23 2 0 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp1_0_712 : contrib (h2Exp 1) (S6.mk 24 0 3 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp1_0_713 : contrib (h2Exp 1) (S6.mk 25 0 0 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp1_0_714 : contrib (h2Exp 1) (S6.mk 26 1 0 0 1 0) 0 = [] := by rfl

lemma contrib0_cExp0_0 : contrib0 (cExp 0) (S6.mk 0 0 9 6 0 13) = [] := by rfl
lemma contrib0_cExp0_1 : contrib0 (cExp 0) (S6.mk 0 0 9 6 6 7) = [] := by rfl
lemma contrib0_cExp0_2 : contrib0 (cExp 0) (S6.mk 0 0 9 6 12 1) = [] := by rfl
lemma contrib0_cExp0_3 : contrib0 (cExp 0) (S6.mk 0 0 9 12 0 7) = [] := by rfl
lemma contrib0_cExp0_4 : contrib0 (cExp 0) (S6.mk 0 0 9 12 6 1) = [] := by rfl
lemma contrib0_cExp0_5 : contrib0 (cExp 0) (S6.mk 0 0 9 18 0 1) = [] := by rfl
lemma contrib0_cExp0_6 : contrib0 (cExp 0) (S6.mk 0 0 11 6 8 3) = [] := by rfl
lemma contrib0_cExp0_7 : contrib0 (cExp 0) (S6.mk 0 0 11 12 2 3) = [] := by rfl
lemma contrib0_cExp0_8 : contrib0 (cExp 0) (S6.mk 0 0 15 6 0 7) = [] := by rfl
lemma contrib0_cExp0_9 : contrib0 (cExp 0) (S6.mk 0 0 15 6 6 1) = [] := by rfl
lemma contrib0_cExp0_10 : contrib0 (cExp 0) (S6.mk 0 0 17 6 2 3) = [] := by rfl
lemma contrib0_cExp0_11 : contrib0 (cExp 0) (S6.mk 0 0 21 6 0 1) = [] := by rfl
lemma contrib0_cExp0_12 : contrib0 (cExp 0) (S6.mk 0 1 12 4 1 10) = [] := by rfl
lemma contrib0_cExp0_13 : contrib0 (cExp 0) (S6.mk 0 1 14 4 3 6) = [] := by rfl
lemma contrib0_cExp0_14 : contrib0 (cExp 0) (S6.mk 0 1 16 4 5 2) = [] := by rfl
lemma contrib0_cExp0_15 : contrib0 (cExp 0) (S6.mk 0 1 18 4 1 4) = [] := by rfl
lemma contrib0_cExp0_16 : contrib0 (cExp 0) (S6.mk 0 2 11 2 4 9) = [] := by rfl
lemma contrib0_cExp0_17 : contrib0 (cExp 0) (S6.mk 0 2 11 2 10 3) = [] := by rfl
lemma contrib0_cExp0_18 : contrib0 (cExp 0) (S6.mk 0 2 11 8 4 3) = [] := by rfl
lemma contrib0_cExp0_19 : contrib0 (cExp 0) (S6.mk 0 2 13 2 0 11) = [] := by rfl
lemma contrib0_cExp0_20 : contrib0 (cExp 0) (S6.mk 0 2 15 2 2 7) = [] := by rfl
lemma contrib0_cExp0_21 : contrib0 (cExp 0) (S6.mk 0 2 17 2 4 3) = [] := by rfl
lemma contrib0_cExp0_22 : contrib0 (cExp 0) (S6.mk 0 2 19 2 0 5) = [] := by rfl
lemma contrib0_cExp0_23 : contrib0 (cExp 0) (S6.mk 0 3 10 6 1 8) = [] := by rfl
lemma contrib0_cExp0_24 : contrib0 (cExp 0) (S6.mk 0 3 10 12 1 2) = [] := by rfl
lemma contrib0_cExp0_25 : contrib0 (cExp 0) (S6.mk 0 3 12 6 3 4) = [] := by rfl
lemma contrib0_cExp0_26 : contrib0 (cExp 0) (S6.mk 0 3 16 6 1 2) = [] := by rfl
lemma contrib0_cExp0_27 : contrib0 (cExp 0) (S6.mk 0 4 11 4 6 3) = [] := by rfl
lemma contrib0_cExp0_28 : contrib0 (cExp 0) (S6.mk 0 4 13 4 2 5) = [] := by rfl
lemma contrib0_cExp0_29 : contrib0 (cExp 0) (S6.mk 0 4 17 4 0 3) = [] := by rfl
lemma contrib0_cExp0_30 : contrib0 (cExp 0) (S6.mk 0 5 10 2 3 8) = [] := by rfl
lemma contrib0_cExp0_31 : contrib0 (cExp 0) (S6.mk 0 5 12 2 5 4) = [] := by rfl
lemma contrib0_cExp0_32 : contrib0 (cExp 0) (S6.mk 0 5 14 2 1 6) = [] := by rfl
lemma contrib0_cExp0_33 : contrib0 (cExp 0) (S6.mk 0 5 16 2 3 2) = [] := by rfl
lemma contrib0_cExp0_34 : contrib0 (cExp 0) (S6.mk 0 6 9 6 0 7) = [] := by rfl
lemma contrib0_cExp0_35 : contrib0 (cExp 0) (S6.mk 0 6 9 6 6 1) = [] := by rfl
lemma contrib0_cExp0_36 : contrib0 (cExp 0) (S6.mk 0 6 9 12 0 1) = [] := by rfl
lemma contrib0_cExp0_37 : contrib0 (cExp 0) (S6.mk 0 6 11 6 2 3) = [] := by rfl
lemma contrib0_cExp0_38 : contrib0 (cExp 0) (S6.mk 0 7 10 4 5 2) = [] := by rfl
lemma contrib0_cExp0_39 : contrib0 (cExp 0) (S6.mk 0 7 12 4 1 4) = [] := by rfl
lemma contrib0_cExp0_40 : contrib0 (cExp 0) (S6.mk 0 8 11 2 4 3) = [] := by rfl
lemma contrib0_cExp0_41 : contrib0 (cExp 0) (S6.mk 0 8 13 2 0 5) = [] := by rfl
lemma contrib0_cExp0_42 : contrib0 (cExp 0) (S6.mk 0 12 9 6 0 1) = [] := by rfl
lemma contrib0_cExp0_43 : contrib0 (cExp 0) (S6.mk 1 0 12 7 0 8) = [] := by rfl
lemma contrib0_cExp0_44 : contrib0 (cExp 0) (S6.mk 1 0 12 7 6 2) = [] := by rfl
lemma contrib0_cExp0_45 : contrib0 (cExp 0) (S6.mk 1 0 14 7 2 4) = [] := by rfl
lemma contrib0_cExp0_46 : contrib0 (cExp 0) (S6.mk 1 0 18 7 0 2) = [] := by rfl
lemma contrib0_cExp0_47 : contrib0 (cExp 0) (S6.mk 1 1 13 5 5 3) = [] := by rfl
lemma contrib0_cExp0_48 : contrib0 (cExp 0) (S6.mk 1 1 15 5 1 5) = [] := by rfl
lemma contrib0_cExp0_49 : contrib0 (cExp 0) (S6.mk 1 2 12 3 2 8) = [] := by rfl
lemma contrib0_cExp0_50 : contrib0 (cExp 0) (S6.mk 1 2 12 9 2 2) = [] := by rfl
lemma contrib0_cExp0_51 : contrib0 (cExp 0) (S6.mk 1 2 14 3 4 4) = [] := by rfl
lemma contrib0_cExp0_52 : contrib0 (cExp 0) (S6.mk 1 2 18 3 2 2) = [] := by rfl
lemma contrib0_cExp0_53 : contrib0 (cExp 0) (S6.mk 1 3 7 1 7 9) = [(S6.mk 0 0 0 0 5 8, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_54 : contrib0 (cExp 0) (S6.mk 1 3 7 1 13 3) = [(S6.mk 0 0 0 0 11 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_55 : contrib0 (cExp 0) (S6.mk 1 3 7 7 7 3) = [(S6.mk 0 0 0 6 5 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_56 : contrib0 (cExp 0) (S6.mk 1 3 9 1 3 11) = [(S6.mk 0 0 2 0 1 10, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_57 : contrib0 (cExp 0) (S6.mk 1 3 9 1 9 5) = [(S6.mk 0 0 2 0 7 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_58 : contrib0 (cExp 0) (S6.mk 1 3 9 7 3 5) = [(S6.mk 0 0 2 6 1 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_59 : contrib0 (cExp 0) (S6.mk 1 3 11 1 5 7) = [(S6.mk 0 0 4 0 3 6, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_60 : contrib0 (cExp 0) (S6.mk 1 3 11 1 11 1) = [(S6.mk 0 0 4 0 9 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_61 : contrib0 (cExp 0) (S6.mk 1 3 11 7 5 1) = [(S6.mk 0 0 4 6 3 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_62 : contrib0 (cExp 0) (S6.mk 1 3 13 1 1 9) = [] := by rfl
lemma contrib0_cExp0_63 : contrib0 (cExp 0) (S6.mk 1 3 13 1 7 3) = [(S6.mk 0 0 6 0 5 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_64 : contrib0 (cExp 0) (S6.mk 1 3 13 7 1 3) = [] := by rfl
lemma contrib0_cExp0_65 : contrib0 (cExp 0) (S6.mk 1 3 15 1 3 5) = [(S6.mk 0 0 8 0 1 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_66 : contrib0 (cExp 0) (S6.mk 1 3 17 1 5 1) = [(S6.mk 0 0 10 0 3 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_67 : contrib0 (cExp 0) (S6.mk 1 4 8 5 6 4) = [(S6.mk 0 1 1 4 4 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_68 : contrib0 (cExp 0) (S6.mk 1 4 10 5 2 6) = [(S6.mk 0 1 3 4 0 5, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_69 : contrib0 (cExp 0) (S6.mk 1 4 12 5 4 2) = [(S6.mk 0 1 5 4 2 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_70 : contrib0 (cExp 0) (S6.mk 1 5 7 3 3 9) = [(S6.mk 0 2 0 2 1 8, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_71 : contrib0 (cExp 0) (S6.mk 1 5 7 3 9 3) = [(S6.mk 0 2 0 2 7 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_72 : contrib0 (cExp 0) (S6.mk 1 5 7 9 3 3) = [(S6.mk 0 2 0 8 1 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_73 : contrib0 (cExp 0) (S6.mk 1 5 9 3 5 5) = [(S6.mk 0 2 2 2 3 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_74 : contrib0 (cExp 0) (S6.mk 1 5 11 3 1 7) = [] := by rfl
lemma contrib0_cExp0_75 : contrib0 (cExp 0) (S6.mk 1 5 11 3 7 1) = [(S6.mk 0 2 4 2 5 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_76 : contrib0 (cExp 0) (S6.mk 1 5 11 9 1 1) = [] := by rfl
lemma contrib0_cExp0_77 : contrib0 (cExp 0) (S6.mk 1 5 13 3 3 3) = [(S6.mk 0 2 6 2 1 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_78 : contrib0 (cExp 0) (S6.mk 1 5 17 3 1 1) = [] := by rfl
lemma contrib0_cExp0_79 : contrib0 (cExp 0) (S6.mk 1 6 6 1 6 8) = [(S6.mk 0 0 0 0 5 8, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_80 : contrib0 (cExp 0) (S6.mk 1 6 6 1 12 2) = [(S6.mk 0 0 0 0 11 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_81 : contrib0 (cExp 0) (S6.mk 1 6 6 7 6 2) = [(S6.mk 0 0 0 6 5 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_82 : contrib0 (cExp 0) (S6.mk 1 6 8 1 2 10) = [(S6.mk 0 0 2 0 1 10, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 1 0 0 9, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_83 : contrib0 (cExp 0) (S6.mk 1 6 8 1 8 4) = [(S6.mk 0 0 2 0 7 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 1 0 6 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_84 : contrib0 (cExp 0) (S6.mk 1 6 8 7 2 4) = [(S6.mk 0 0 2 6 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 1 6 0 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_85 : contrib0 (cExp 0) (S6.mk 1 6 10 1 4 6) = [(S6.mk 0 0 4 0 3 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 3 0 2 5, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_86 : contrib0 (cExp 0) (S6.mk 1 6 10 1 10 0) = [(S6.mk 0 0 4 0 9 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_87 : contrib0 (cExp 0) (S6.mk 1 6 10 7 4 0) = [(S6.mk 0 0 4 6 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_88 : contrib0 (cExp 0) (S6.mk 1 6 12 1 6 2) = [(S6.mk 0 0 6 0 5 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 5 0 4 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_89 : contrib0 (cExp 0) (S6.mk 1 6 14 1 2 4) = [(S6.mk 0 0 8 0 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 7 0 0 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_90 : contrib0 (cExp 0) (S6.mk 1 7 7 5 5 3) = [(S6.mk 0 1 1 4 4 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 0 4 3 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_91 : contrib0 (cExp 0) (S6.mk 1 7 9 5 1 5) = [(S6.mk 0 1 3 4 0 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_92 : contrib0 (cExp 0) (S6.mk 1 7 11 5 3 1) = [(S6.mk 0 1 5 4 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 4 4 1 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_93 : contrib0 (cExp 0) (S6.mk 1 8 6 3 2 8) = [(S6.mk 0 2 0 2 1 8, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_94 : contrib0 (cExp 0) (S6.mk 1 8 6 3 8 2) = [(S6.mk 0 2 0 2 7 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_95 : contrib0 (cExp 0) (S6.mk 1 8 6 9 2 2) = [(S6.mk 0 2 0 8 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_96 : contrib0 (cExp 0) (S6.mk 1 8 8 3 4 4) = [(S6.mk 0 2 2 2 3 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 1 2 2 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_97 : contrib0 (cExp 0) (S6.mk 1 8 10 3 6 0) = [(S6.mk 0 2 4 2 5 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_98 : contrib0 (cExp 0) (S6.mk 1 8 12 3 2 2) = [(S6.mk 0 2 6 2 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 5 2 0 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_99 : contrib0 (cExp 0) (S6.mk 1 9 7 1 1 9) = [(S6.mk 0 3 1 0 0 9, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_100 : contrib0 (cExp 0) (S6.mk 1 9 9 1 3 5) = [(S6.mk 0 3 3 0 2 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 6 2 0 1 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_101 : contrib0 (cExp 0) (S6.mk 1 9 11 1 5 1) = [(S6.mk 0 3 5 0 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 6 4 0 3 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_102 : contrib0 (cExp 0) (S6.mk 1 9 13 1 1 3) = [(S6.mk 0 3 7 0 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_103 : contrib0 (cExp 0) (S6.mk 1 10 6 5 4 2) = [(S6.mk 0 4 0 4 3 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_104 : contrib0 (cExp 0) (S6.mk 1 10 10 5 2 0) = [(S6.mk 0 4 4 4 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_105 : contrib0 (cExp 0) (S6.mk 1 11 7 3 3 3) = [(S6.mk 0 5 1 2 2 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 8 0 2 1 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_106 : contrib0 (cExp 0) (S6.mk 1 11 11 3 1 1) = [(S6.mk 0 5 5 2 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_107 : contrib0 (cExp 0) (S6.mk 1 12 8 1 2 4) = [(S6.mk 0 6 2 0 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 9 1 0 0 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_108 : contrib0 (cExp 0) (S6.mk 1 14 6 3 2 2) = [(S6.mk 0 8 0 2 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_109 : contrib0 (cExp 0) (S6.mk 2 0 9 2 6 9) = [(S6.mk 0 0 0 0 5 8, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_110 : contrib0 (cExp 0) (S6.mk 2 0 9 8 6 3) = [(S6.mk 0 0 0 6 5 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_111 : contrib0 (cExp 0) (S6.mk 2 0 11 2 2 11) = [(S6.mk 0 0 2 0 1 10, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_112 : contrib0 (cExp 0) (S6.mk 2 0 11 8 2 5) = [(S6.mk 0 0 2 6 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_113 : contrib0 (cExp 0) (S6.mk 2 0 13 2 4 7) = [(S6.mk 0 0 4 0 3 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_114 : contrib0 (cExp 0) (S6.mk 2 0 13 2 10 1) = [(S6.mk 0 0 4 0 9 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_115 : contrib0 (cExp 0) (S6.mk 2 0 15 2 6 3) = [(S6.mk 0 0 6 0 5 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_116 : contrib0 (cExp 0) (S6.mk 2 0 17 2 2 5) = [(S6.mk 0 0 8 0 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_117 : contrib0 (cExp 0) (S6.mk 2 1 12 6 1 6) = [(S6.mk 0 1 3 4 0 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_118 : contrib0 (cExp 0) (S6.mk 2 1 14 6 3 2) = [(S6.mk 0 1 5 4 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_119 : contrib0 (cExp 0) (S6.mk 2 2 9 4 2 9) = [(S6.mk 0 2 0 2 1 8, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_120 : contrib0 (cExp 0) (S6.mk 2 2 9 4 8 3) = [(S6.mk 0 2 0 2 7 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_121 : contrib0 (cExp 0) (S6.mk 2 2 9 10 2 3) = [(S6.mk 0 2 0 8 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_122 : contrib0 (cExp 0) (S6.mk 2 2 11 4 4 5) = [(S6.mk 0 2 2 2 3 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_123 : contrib0 (cExp 0) (S6.mk 2 2 13 4 6 1) = [(S6.mk 0 2 4 2 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_124 : contrib0 (cExp 0) (S6.mk 2 2 15 4 2 3) = [(S6.mk 0 2 6 2 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_125 : contrib0 (cExp 0) (S6.mk 2 3 8 2 5 8) = [(S6.mk 1 0 1 1 3 7, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_126 : contrib0 (cExp 0) (S6.mk 2 3 8 2 11 2) = [(S6.mk 1 0 1 1 9 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_127 : contrib0 (cExp 0) (S6.mk 2 3 8 8 5 2) = [(S6.mk 1 0 1 7 3 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_128 : contrib0 (cExp 0) (S6.mk 2 3 10 2 1 10) = [(S6.mk 0 3 1 0 0 9, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_129 : contrib0 (cExp 0) (S6.mk 2 3 10 2 7 4) = [(S6.mk 1 0 3 1 5 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 1 0 6 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_130 : contrib0 (cExp 0) (S6.mk 2 3 12 2 3 6) = [(S6.mk 1 0 5 1 1 5, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 3 0 2 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_131 : contrib0 (cExp 0) (S6.mk 2 3 14 2 5 2) = [(S6.mk 1 0 7 1 3 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 5 0 4 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_132 : contrib0 (cExp 0) (S6.mk 2 3 16 2 1 4) = [(S6.mk 0 3 7 0 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_133 : contrib0 (cExp 0) (S6.mk 2 4 7 6 2 7) = [(S6.mk 1 1 0 5 0 6, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_134 : contrib0 (cExp 0) (S6.mk 2 4 7 6 8 1) = [(S6.mk 1 1 0 5 6 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_135 : contrib0 (cExp 0) (S6.mk 2 4 9 6 4 3) = [(S6.mk 1 1 2 5 2 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 0 4 3 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_136 : contrib0 (cExp 0) (S6.mk 2 4 13 6 2 1) = [(S6.mk 1 1 6 5 0 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 4 4 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_137 : contrib0 (cExp 0) (S6.mk 2 5 8 4 7 2) = [(S6.mk 1 2 1 3 5 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_138 : contrib0 (cExp 0) (S6.mk 2 5 14 4 1 2) = [(S6.mk 0 5 5 2 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_139 : contrib0 (cExp 0) (S6.mk 2 6 7 2 10 1) = [(S6.mk 1 0 1 1 9 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 0 1 8 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_140 : contrib0 (cExp 0) (S6.mk 2 6 7 8 4 1) = [(S6.mk 1 0 1 7 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 0 7 2 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_141 : contrib0 (cExp 0) (S6.mk 2 6 9 2 6 3) = [(S6.mk 1 0 3 1 5 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 2 1 4 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 6 0 0 5 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_142 : contrib0 (cExp 0) (S6.mk 2 6 11 2 2 5) = [(S6.mk 1 0 5 1 1 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 4 1 0 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 6 2 0 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_143 : contrib0 (cExp 0) (S6.mk 2 6 13 2 4 1) = [(S6.mk 1 0 7 1 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 6 1 2 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 6 4 0 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_144 : contrib0 (cExp 0) (S6.mk 2 7 6 6 1 6) = [(S6.mk 1 1 0 5 0 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_145 : contrib0 (cExp 0) (S6.mk 2 7 6 6 7 0) = [(S6.mk 1 1 0 5 6 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_146 : contrib0 (cExp 0) (S6.mk 2 7 6 12 1 0) = [(S6.mk 1 1 0 11 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_147 : contrib0 (cExp 0) (S6.mk 2 7 8 6 3 2) = [(S6.mk 1 1 2 5 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 1 5 1 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_148 : contrib0 (cExp 0) (S6.mk 2 9 6 2 3 6) = [(S6.mk 1 3 0 1 2 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_149 : contrib0 (cExp 0) (S6.mk 2 9 6 2 9 0) = [(S6.mk 1 3 0 1 8 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_150 : contrib0 (cExp 0) (S6.mk 2 9 6 8 3 0) = [(S6.mk 1 3 0 7 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_151 : contrib0 (cExp 0) (S6.mk 2 9 8 2 5 2) = [(S6.mk 1 3 2 1 4 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 1 1 3 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_152 : contrib0 (cExp 0) (S6.mk 2 9 12 2 3 0) = [(S6.mk 1 3 6 1 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_153 : contrib0 (cExp 0) (S6.mk 2 10 7 6 2 1) = [(S6.mk 1 4 1 5 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 7 0 5 0 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_154 : contrib0 (cExp 0) (S6.mk 2 11 6 4 5 0) = [(S6.mk 1 5 0 3 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_155 : contrib0 (cExp 0) (S6.mk 2 11 8 4 1 2) = [(S6.mk 1 5 2 3 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_156 : contrib0 (cExp 0) (S6.mk 2 12 7 2 4 1) = [(S6.mk 1 6 1 1 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 9 0 1 2 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_157 : contrib0 (cExp 0) (S6.mk 2 15 6 2 3 0) = [(S6.mk 1 9 0 1 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_158 : contrib0 (cExp 0) (S6.mk 3 0 12 3 6 4) = [(S6.mk 1 0 3 1 5 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_159 : contrib0 (cExp 0) (S6.mk 3 1 9 1 1 13) = [] := by rfl
lemma contrib0_cExp0_160 : contrib0 (cExp 0) (S6.mk 3 1 9 1 7 7) = [] := by rfl
lemma contrib0_cExp0_161 : contrib0 (cExp 0) (S6.mk 3 1 9 1 13 1) = [] := by rfl
lemma contrib0_cExp0_162 : contrib0 (cExp 0) (S6.mk 3 1 9 7 1 7) = [(S6.mk 1 1 0 5 0 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_163 : contrib0 (cExp 0) (S6.mk 3 1 9 7 7 1) = [(S6.mk 1 1 0 5 6 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_164 : contrib0 (cExp 0) (S6.mk 3 1 9 13 1 1) = [(S6.mk 1 1 0 11 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_165 : contrib0 (cExp 0) (S6.mk 3 1 15 1 7 1) = [] := by rfl
lemma contrib0_cExp0_166 : contrib0 (cExp 0) (S6.mk 3 3 11 3 5 3) = [(S6.mk 2 0 4 2 3 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 2 1 4 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_167 : contrib0 (cExp 0) (S6.mk 3 3 15 3 3 1) = [(S6.mk 2 0 8 2 1 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 6 1 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_168 : contrib0 (cExp 0) (S6.mk 4 0 9 4 6 5) = [(S6.mk 2 0 0 2 5 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_169 : contrib0 (cExp 0) (S6.mk 4 0 11 4 2 7) = [(S6.mk 2 0 2 2 1 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_170 : contrib0 (cExp 0) (S6.mk 4 0 11 4 8 1) = [(S6.mk 2 0 2 2 7 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_171 : contrib0 (cExp 0) (S6.mk 4 0 11 10 2 1) = [(S6.mk 2 0 2 8 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_172 : contrib0 (cExp 0) (S6.mk 4 0 17 4 2 1) = [(S6.mk 2 0 8 2 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_173 : contrib0 (cExp 0) (S6.mk 4 1 6 2 7 8) = [(S6.mk 0 0 0 0 5 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 0 0 5 8, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_174 : contrib0 (cExp 0) (S6.mk 4 1 6 2 13 2) = [(S6.mk 0 0 0 0 11 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 0 0 11 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_175 : contrib0 (cExp 0) (S6.mk 4 1 6 8 7 2) = [(S6.mk 0 0 0 6 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 0 6 5 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_176 : contrib0 (cExp 0) (S6.mk 4 1 8 2 3 10) = [(S6.mk 0 0 2 0 1 10, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 2 0 1 10, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_177 : contrib0 (cExp 0) (S6.mk 4 1 8 2 9 4) = [(S6.mk 0 0 2 0 7 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 2 0 7 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_178 : contrib0 (cExp 0) (S6.mk 4 1 8 8 3 4) = [(S6.mk 0 0 2 6 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 2 6 1 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_179 : contrib0 (cExp 0) (S6.mk 4 1 10 2 5 6) = [(S6.mk 0 0 4 0 3 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 4 0 3 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 1 0 4 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_180 : contrib0 (cExp 0) (S6.mk 4 1 10 2 11 0) = [(S6.mk 0 0 4 0 9 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 4 0 9 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_181 : contrib0 (cExp 0) (S6.mk 4 1 10 8 5 0) = [(S6.mk 0 0 4 6 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 4 6 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_182 : contrib0 (cExp 0) (S6.mk 4 1 12 2 7 2) = [(S6.mk 0 0 6 0 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 6 0 5 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 3 0 6 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_183 : contrib0 (cExp 0) (S6.mk 4 1 14 2 3 4) = [(S6.mk 0 0 8 0 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 8 0 1 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 5 0 2 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_184 : contrib0 (cExp 0) (S6.mk 4 1 16 2 5 0) = [(S6.mk 0 0 10 0 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 10 0 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_185 : contrib0 (cExp 0) (S6.mk 4 1 18 2 1 2) = [(S6.mk 2 1 9 0 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_186 : contrib0 (cExp 0) (S6.mk 4 2 7 0 6 9) = [(S6.mk 0 0 0 0 5 8, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_187 : contrib0 (cExp 0) (S6.mk 4 2 7 0 12 3) = [(S6.mk 0 0 0 0 11 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_188 : contrib0 (cExp 0) (S6.mk 4 2 7 6 6 3) = [(S6.mk 0 1 1 4 4 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 0 6 5 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 1 1 4 4 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_189 : contrib0 (cExp 0) (S6.mk 4 2 9 0 2 11) = [(S6.mk 0 0 2 0 1 10, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_190 : contrib0 (cExp 0) (S6.mk 4 2 9 0 8 5) = [(S6.mk 0 0 2 0 7 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_191 : contrib0 (cExp 0) (S6.mk 4 2 9 6 2 5) = [(S6.mk 0 1 3 4 0 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 2 6 1 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 1 3 4 0 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 2 0 4 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_192 : contrib0 (cExp 0) (S6.mk 4 2 11 0 4 7) = [(S6.mk 0 0 4 0 3 6, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_193 : contrib0 (cExp 0) (S6.mk 4 2 11 0 10 1) = [(S6.mk 0 0 4 0 9 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_194 : contrib0 (cExp 0) (S6.mk 4 2 11 6 4 1) = [(S6.mk 0 1 5 4 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 4 6 3 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 1 5 4 2 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 2 2 4 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_195 : contrib0 (cExp 0) (S6.mk 4 2 13 0 6 3) = [(S6.mk 0 0 6 0 5 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_196 : contrib0 (cExp 0) (S6.mk 4 2 15 0 2 5) = [(S6.mk 0 0 8 0 1 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_197 : contrib0 (cExp 0) (S6.mk 4 2 17 0 4 1) = [(S6.mk 0 0 10 0 3 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_198 : contrib0 (cExp 0) (S6.mk 4 3 6 4 3 8) = [(S6.mk 0 2 0 2 1 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 0 2 1 8, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_199 : contrib0 (cExp 0) (S6.mk 4 3 6 4 9 2) = [(S6.mk 0 2 0 2 7 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 0 2 7 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_200 : contrib0 (cExp 0) (S6.mk 4 3 6 10 3 2) = [(S6.mk 0 2 0 8 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 0 8 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_201 : contrib0 (cExp 0) (S6.mk 4 3 8 4 5 4) = [(S6.mk 0 2 2 2 3 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 1 4 4 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 1 3 3 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 2 2 3 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_202 : contrib0 (cExp 0) (S6.mk 4 3 10 4 7 0) = [(S6.mk 0 2 4 2 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 4 2 5 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_203 : contrib0 (cExp 0) (S6.mk 4 3 12 4 3 2) = [(S6.mk 0 2 6 2 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 5 4 2 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 5 3 1 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 6 2 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 3 2 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_204 : contrib0 (cExp 0) (S6.mk 4 4 7 2 2 9) = [(S6.mk 0 3 1 0 0 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 0 2 1 8, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 1 0 8, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 1 0 0 9, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_205 : contrib0 (cExp 0) (S6.mk 4 4 7 2 8 3) = [(S6.mk 0 3 1 0 6 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 0 2 7 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 1 6 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 1 0 6 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_206 : contrib0 (cExp 0) (S6.mk 4 4 7 8 2 3) = [(S6.mk 0 3 1 6 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 0 8 1 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 7 0 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 1 6 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_207 : contrib0 (cExp 0) (S6.mk 4 4 9 2 4 5) = [(S6.mk 0 3 3 0 2 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 2 2 3 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 2 1 2 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 3 0 2 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 4 0 0 3 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_208 : contrib0 (cExp 0) (S6.mk 4 4 11 2 6 1) = [(S6.mk 0 3 5 0 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 4 2 5 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 4 1 4 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 5 0 4 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 4 2 0 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_209 : contrib0 (cExp 0) (S6.mk 4 4 13 2 2 3) = [(S6.mk 0 3 7 0 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 6 2 1 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 6 1 0 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 7 0 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 4 4 0 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_210 : contrib0 (cExp 0) (S6.mk 4 5 6 0 5 8) = [(S6.mk 0 0 0 0 5 8, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_211 : contrib0 (cExp 0) (S6.mk 4 5 6 0 11 2) = [(S6.mk 0 0 0 0 11 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_212 : contrib0 (cExp 0) (S6.mk 4 5 6 6 5 2) = [(S6.mk 0 4 0 4 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 0 6 5 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 4 0 4 3 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_213 : contrib0 (cExp 0) (S6.mk 4 5 8 0 1 10) = [(S6.mk 0 0 2 0 1 10, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 1 0 0 9, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_214 : contrib0 (cExp 0) (S6.mk 4 5 8 0 7 4) = [(S6.mk 0 0 2 0 7 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 1 0 6 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_215 : contrib0 (cExp 0) (S6.mk 4 5 8 6 1 4) = [(S6.mk 0 0 2 6 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 1 6 0 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_216 : contrib0 (cExp 0) (S6.mk 4 5 10 0 3 6) = [(S6.mk 0 0 4 0 3 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 3 0 2 5, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_217 : contrib0 (cExp 0) (S6.mk 4 5 10 0 9 0) = [(S6.mk 0 0 4 0 9 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_218 : contrib0 (cExp 0) (S6.mk 4 5 10 6 3 0) = [(S6.mk 0 4 4 4 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 4 6 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 4 4 4 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_219 : contrib0 (cExp 0) (S6.mk 4 5 12 0 5 2) = [(S6.mk 0 0 6 0 5 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 5 0 4 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_220 : contrib0 (cExp 0) (S6.mk 4 5 14 0 1 4) = [(S6.mk 0 0 8 0 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 7 0 0 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_221 : contrib0 (cExp 0) (S6.mk 4 5 16 0 3 0) = [(S6.mk 0 0 10 0 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_222 : contrib0 (cExp 0) (S6.mk 4 6 7 4 4 3) = [(S6.mk 0 5 1 2 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 1 4 4 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 1 3 3 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 0 4 3 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 0 3 2 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 1 2 2 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_223 : contrib0 (cExp 0) (S6.mk 4 6 9 4 0 5) = [(S6.mk 0 1 3 4 0 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_224 : contrib0 (cExp 0) (S6.mk 4 6 11 4 2 1) = [(S6.mk 0 5 5 2 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 5 4 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 5 3 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 4 4 1 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 4 3 0 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 5 2 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 6 2 2 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_225 : contrib0 (cExp 0) (S6.mk 4 7 6 2 1 8) = [(S6.mk 0 2 0 2 1 8, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 1 0 8, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_226 : contrib0 (cExp 0) (S6.mk 4 7 6 2 7 2) = [(S6.mk 0 6 0 0 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 0 2 7 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 1 6 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 6 0 0 5 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_227 : contrib0 (cExp 0) (S6.mk 4 7 6 8 1 2) = [(S6.mk 0 2 0 8 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 7 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_228 : contrib0 (cExp 0) (S6.mk 4 7 8 2 3 4) = [(S6.mk 0 6 2 0 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 2 2 3 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 2 1 2 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 1 2 2 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 1 1 1 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 6 2 0 1 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_229 : contrib0 (cExp 0) (S6.mk 4 7 10 2 5 0) = [(S6.mk 0 6 4 0 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 4 2 5 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 4 1 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 6 4 0 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_230 : contrib0 (cExp 0) (S6.mk 4 7 12 2 1 2) = [(S6.mk 0 2 6 2 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 6 1 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 5 2 0 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 7 3 0 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_231 : contrib0 (cExp 0) (S6.mk 4 8 7 0 6 3) = [(S6.mk 0 3 1 0 6 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 6 0 0 5 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_232 : contrib0 (cExp 0) (S6.mk 4 8 7 6 0 3) = [(S6.mk 0 3 1 6 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_233 : contrib0 (cExp 0) (S6.mk 4 8 9 0 2 5) = [(S6.mk 0 3 3 0 2 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 6 2 0 1 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_234 : contrib0 (cExp 0) (S6.mk 4 8 11 0 4 1) = [(S6.mk 0 3 5 0 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 6 4 0 3 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_235 : contrib0 (cExp 0) (S6.mk 4 8 13 0 0 3) = [(S6.mk 0 3 7 0 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_236 : contrib0 (cExp 0) (S6.mk 4 9 6 4 3 2) = [(S6.mk 0 8 0 2 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 0 4 3 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 0 3 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 8 0 2 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_237 : contrib0 (cExp 0) (S6.mk 4 9 10 4 1 0) = [(S6.mk 0 4 4 4 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 4 3 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_238 : contrib0 (cExp 0) (S6.mk 4 10 7 2 2 3) = [(S6.mk 0 9 1 0 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 1 2 2 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 1 1 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 8 0 2 1 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 7 0 1 0 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 9 1 0 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_239 : contrib0 (cExp 0) (S6.mk 4 10 11 2 0 1) = [(S6.mk 0 5 5 2 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_240 : contrib0 (cExp 0) (S6.mk 4 11 6 0 5 2) = [(S6.mk 0 6 0 0 5 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_241 : contrib0 (cExp 0) (S6.mk 4 11 8 0 1 4) = [(S6.mk 0 6 2 0 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 9 1 0 0 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_242 : contrib0 (cExp 0) (S6.mk 4 11 10 0 3 0) = [(S6.mk 0 6 4 0 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_243 : contrib0 (cExp 0) (S6.mk 4 13 6 2 1 2) = [(S6.mk 0 8 0 2 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 7 0 1 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_244 : contrib0 (cExp 0) (S6.mk 4 14 7 0 0 3) = [(S6.mk 0 9 1 0 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_245 : contrib0 (cExp 0) (S6.mk 5 0 10 5 4 4) = [(S6.mk 3 0 1 3 3 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_246 : contrib0 (cExp 0) (S6.mk 5 0 12 5 0 6) = [] := by rfl
lemma contrib0_cExp0_247 : contrib0 (cExp 0) (S6.mk 5 0 14 5 2 2) = [(S6.mk 3 0 5 3 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_248 : contrib0 (cExp 0) (S6.mk 5 1 7 3 5 7) = [(S6.mk 1 0 1 1 3 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 1 1 3 7, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_249 : contrib0 (cExp 0) (S6.mk 5 1 7 3 11 1) = [(S6.mk 1 0 1 1 9 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 1 1 9 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_250 : contrib0 (cExp 0) (S6.mk 5 1 7 9 5 1) = [(S6.mk 1 0 1 7 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 1 7 3 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_251 : contrib0 (cExp 0) (S6.mk 5 1 9 3 1 9) = [(S6.mk 3 1 0 1 0 8, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_252 : contrib0 (cExp 0) (S6.mk 5 1 9 3 7 3) = [(S6.mk 1 0 3 1 5 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 3 1 5 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 0 1 6 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_253 : contrib0 (cExp 0) (S6.mk 5 1 9 9 1 3) = [(S6.mk 3 1 0 7 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_254 : contrib0 (cExp 0) (S6.mk 5 1 11 3 3 5) = [(S6.mk 1 0 5 1 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 5 1 1 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 2 1 2 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_255 : contrib0 (cExp 0) (S6.mk 5 1 13 3 5 1) = [(S6.mk 1 0 7 1 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 7 1 3 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 4 1 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_256 : contrib0 (cExp 0) (S6.mk 5 1 15 3 1 3) = [(S6.mk 3 1 6 1 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_257 : contrib0 (cExp 0) (S6.mk 5 2 6 7 2 6) = [(S6.mk 1 1 0 5 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 0 5 0 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_258 : contrib0 (cExp 0) (S6.mk 5 2 6 13 2 0) = [(S6.mk 1 1 0 11 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 0 11 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_259 : contrib0 (cExp 0) (S6.mk 5 2 8 1 4 8) = [(S6.mk 1 0 1 1 3 7, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_260 : contrib0 (cExp 0) (S6.mk 5 2 8 1 10 2) = [(S6.mk 1 0 1 1 9 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_261 : contrib0 (cExp 0) (S6.mk 5 2 8 7 4 2) = [(S6.mk 1 1 2 5 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 1 7 3 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 1 2 5 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_262 : contrib0 (cExp 0) (S6.mk 5 2 10 1 0 10) = [] := by rfl
lemma contrib0_cExp0_263 : contrib0 (cExp 0) (S6.mk 5 2 10 1 6 4) = [(S6.mk 1 0 3 1 5 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_264 : contrib0 (cExp 0) (S6.mk 5 2 10 7 0 4) = [] := by rfl
lemma contrib0_cExp0_265 : contrib0 (cExp 0) (S6.mk 5 2 12 1 2 6) = [(S6.mk 1 0 5 1 1 5, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_266 : contrib0 (cExp 0) (S6.mk 5 2 12 7 2 0) = [(S6.mk 1 1 6 5 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 6 5 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_267 : contrib0 (cExp 0) (S6.mk 5 2 14 1 4 2) = [(S6.mk 1 0 7 1 3 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_268 : contrib0 (cExp 0) (S6.mk 5 2 16 1 0 4) = [] := by rfl
lemma contrib0_cExp0_269 : contrib0 (cExp 0) (S6.mk 5 3 7 5 1 7) = [(S6.mk 1 1 0 5 0 6, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_270 : contrib0 (cExp 0) (S6.mk 5 3 7 5 7 1) = [(S6.mk 1 2 1 3 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 0 5 6 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 0 4 5 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 1 3 5 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_271 : contrib0 (cExp 0) (S6.mk 5 3 7 11 1 1) = [(S6.mk 1 1 0 11 0 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_272 : contrib0 (cExp 0) (S6.mk 5 3 9 5 3 3) = [(S6.mk 1 2 3 3 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 2 5 2 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 2 4 1 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 3 3 1 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 3 0 3 2 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_273 : contrib0 (cExp 0) (S6.mk 5 3 13 5 1 1) = [(S6.mk 1 1 6 5 0 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 4 3 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_274 : contrib0 (cExp 0) (S6.mk 5 4 6 3 4 6) = [(S6.mk 1 3 0 1 2 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 0 1 2 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_275 : contrib0 (cExp 0) (S6.mk 5 4 6 3 10 0) = [(S6.mk 1 3 0 1 8 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 0 1 8 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_276 : contrib0 (cExp 0) (S6.mk 5 4 6 9 4 0) = [(S6.mk 1 3 0 7 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 0 7 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_277 : contrib0 (cExp 0) (S6.mk 5 4 8 3 6 2) = [(S6.mk 1 3 2 1 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 1 3 5 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 1 2 4 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 2 1 4 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_278 : contrib0 (cExp 0) (S6.mk 5 4 10 3 2 4) = [(S6.mk 1 3 4 1 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 3 3 1 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 3 2 0 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 4 1 0 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 4 1 1 1 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_279 : contrib0 (cExp 0) (S6.mk 5 4 12 3 4 0) = [(S6.mk 1 3 6 1 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 6 1 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_280 : contrib0 (cExp 0) (S6.mk 5 4 14 3 0 2) = [] := by rfl
lemma contrib0_cExp0_281 : contrib0 (cExp 0) (S6.mk 5 5 7 1 3 7) = [(S6.mk 1 0 1 1 3 7, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 3 0 1 2 6, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 0 0 1 6, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_282 : contrib0 (cExp 0) (S6.mk 5 5 7 1 9 1) = [(S6.mk 1 0 1 1 9 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 3 0 1 8 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 0 0 7 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_283 : contrib0 (cExp 0) (S6.mk 5 5 7 7 3 1) = [(S6.mk 1 4 1 5 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 1 7 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 3 0 7 2 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 0 6 1 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 1 5 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_284 : contrib0 (cExp 0) (S6.mk 5 5 9 1 5 3) = [(S6.mk 1 0 3 1 5 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 3 2 1 4 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 2 0 3 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_285 : contrib0 (cExp 0) (S6.mk 5 5 11 1 1 5) = [(S6.mk 1 0 5 1 1 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 3 4 1 0 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_286 : contrib0 (cExp 0) (S6.mk 5 5 13 1 3 1) = [(S6.mk 1 0 7 1 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 3 6 1 2 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 6 0 1 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_287 : contrib0 (cExp 0) (S6.mk 5 6 6 5 0 6) = [(S6.mk 1 1 0 5 0 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_288 : contrib0 (cExp 0) (S6.mk 5 6 6 5 6 0) = [(S6.mk 1 5 0 3 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 0 5 6 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 0 4 5 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 0 3 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_289 : contrib0 (cExp 0) (S6.mk 5 6 8 5 2 2) = [(S6.mk 1 5 2 3 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 2 5 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 2 4 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 1 5 1 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 1 4 0 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 2 3 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_290 : contrib0 (cExp 0) (S6.mk 5 6 12 5 0 0) = [(S6.mk 1 1 6 5 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_291 : contrib0 (cExp 0) (S6.mk 5 7 7 3 5 1) = [(S6.mk 1 6 1 1 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 1 3 5 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 1 2 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 0 3 4 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 4 0 2 3 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 1 1 3 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_292 : contrib0 (cExp 0) (S6.mk 5 7 9 3 1 3) = [(S6.mk 1 2 3 3 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 3 2 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 2 3 0 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 7 0 1 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_293 : contrib0 (cExp 0) (S6.mk 5 8 6 1 2 6) = [(S6.mk 1 3 0 1 2 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 0 0 1 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_294 : contrib0 (cExp 0) (S6.mk 5 8 6 1 8 0) = [(S6.mk 1 3 0 1 8 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 0 0 7 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_295 : contrib0 (cExp 0) (S6.mk 5 8 6 7 2 0) = [(S6.mk 1 7 0 5 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 0 7 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 0 6 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 7 0 5 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_296 : contrib0 (cExp 0) (S6.mk 5 8 8 1 4 2) = [(S6.mk 1 3 2 1 4 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 2 0 3 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 1 1 3 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 5 1 0 2 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_297 : contrib0 (cExp 0) (S6.mk 5 8 12 1 2 0) = [(S6.mk 1 3 6 1 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 6 0 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_298 : contrib0 (cExp 0) (S6.mk 5 9 7 5 1 1) = [(S6.mk 1 4 1 5 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 1 4 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 7 0 5 0 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_299 : contrib0 (cExp 0) (S6.mk 5 10 6 3 4 0) = [(S6.mk 1 9 0 1 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 0 3 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 4 0 2 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 9 0 1 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_300 : contrib0 (cExp 0) (S6.mk 5 10 8 3 0 2) = [(S6.mk 1 5 2 3 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_301 : contrib0 (cExp 0) (S6.mk 5 11 7 1 3 1) = [(S6.mk 1 6 1 1 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 5 1 0 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 9 0 1 2 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 8 0 0 1 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_302 : contrib0 (cExp 0) (S6.mk 5 14 6 1 2 0) = [(S6.mk 1 9 0 1 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 8 0 0 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp0_303 : contrib0 (cExp 0) (S6.mk 6 0 7 0 4 11) = [] := by rfl
lemma contrib0_cExp0_304 : contrib0 (cExp 0) (S6.mk 6 0 7 0 10 5) = [] := by rfl
lemma contrib0_cExp0_305 : contrib0 (cExp 0) (S6.mk 6 0 7 6 4 5) = [] := by rfl
lemma contrib0_cExp0_306 : contrib0 (cExp 0) (S6.mk 6 0 9 0 0 13) = [] := by rfl
lemma contrib0_cExp0_307 : contrib0 (cExp 0) (S6.mk 6 0 9 0 6 7) = [] := by rfl
lemma contrib0_cExp0_308 : contrib0 (cExp 0) (S6.mk 6 0 9 0 12 1) = [] := by rfl
lemma contrib0_cExp0_309 : contrib0 (cExp 0) (S6.mk 6 0 9 6 0 7) = [] := by rfl
lemma contrib0_cExp0_310 : contrib0 (cExp 0) (S6.mk 6 0 9 6 6 1) = [(S6.mk 4 0 0 4 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_311 : contrib0 (cExp 0) (S6.mk 6 0 9 12 0 1) = [] := by rfl
lemma contrib0_cExp0_312 : contrib0 (cExp 0) (S6.mk 6 0 11 0 2 9) = [] := by rfl
lemma contrib0_cExp0_313 : contrib0 (cExp 0) (S6.mk 6 0 11 0 8 3) = [] := by rfl
lemma contrib0_cExp0_314 : contrib0 (cExp 0) (S6.mk 6 0 11 6 2 3) = [(S6.mk 4 0 2 4 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_315 : contrib0 (cExp 0) (S6.mk 6 0 13 0 4 5) = [] := by rfl
lemma contrib0_cExp0_316 : contrib0 (cExp 0) (S6.mk 6 0 15 0 0 7) = [] := by rfl
lemma contrib0_cExp0_317 : contrib0 (cExp 0) (S6.mk 6 0 15 0 6 1) = [] := by rfl
lemma contrib0_cExp0_318 : contrib0 (cExp 0) (S6.mk 6 0 15 6 0 1) = [] := by rfl
lemma contrib0_cExp0_319 : contrib0 (cExp 0) (S6.mk 6 0 17 0 2 3) = [] := by rfl
lemma contrib0_cExp0_320 : contrib0 (cExp 0) (S6.mk 6 0 21 0 0 1) = [] := by rfl
lemma contrib0_cExp0_321 : contrib0 (cExp 0) (S6.mk 6 1 6 4 7 4) = [(S6.mk 2 0 0 2 5 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 0 2 5 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_322 : contrib0 (cExp 0) (S6.mk 6 1 8 4 3 6) = [(S6.mk 2 0 2 2 1 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 2 2 1 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_323 : contrib0 (cExp 0) (S6.mk 6 1 8 4 9 0) = [(S6.mk 2 0 2 2 7 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 2 2 7 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_324 : contrib0 (cExp 0) (S6.mk 6 1 8 10 3 0) = [(S6.mk 2 0 2 8 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 2 8 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_325 : contrib0 (cExp 0) (S6.mk 6 1 10 4 5 2) = [(S6.mk 2 0 4 2 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 4 2 3 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 1 2 4 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_326 : contrib0 (cExp 0) (S6.mk 6 1 12 4 1 4) = [(S6.mk 4 1 3 2 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_327 : contrib0 (cExp 0) (S6.mk 6 1 14 4 3 0) = [(S6.mk 2 0 8 2 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 8 2 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_328 : contrib0 (cExp 0) (S6.mk 6 2 9 2 2 7) = [(S6.mk 2 1 3 0 0 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 2 2 1 6, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 1 3 0 0 7, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 2 0 0 1 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_329 : contrib0 (cExp 0) (S6.mk 6 2 9 2 8 1) = [(S6.mk 2 1 3 0 6 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 2 2 7 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 1 3 0 6 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 2 0 0 7 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_330 : contrib0 (cExp 0) (S6.mk 6 2 9 8 2 1) = [(S6.mk 2 1 3 6 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 2 8 1 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 1 3 6 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 2 0 6 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_331 : contrib0 (cExp 0) (S6.mk 6 2 15 2 2 1) = [(S6.mk 2 1 9 0 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 8 2 1 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 1 9 0 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 2 6 0 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_332 : contrib0 (cExp 0) (S6.mk 6 3 10 0 1 8) = [(S6.mk 2 1 3 0 0 7, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_333 : contrib0 (cExp 0) (S6.mk 6 3 10 6 1 2) = [(S6.mk 2 1 3 6 0 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 1 4 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_334 : contrib0 (cExp 0) (S6.mk 6 3 16 0 1 2) = [(S6.mk 2 1 9 0 0 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_335 : contrib0 (cExp 0) (S6.mk 6 4 11 4 0 3) = [] := by rfl
lemma contrib0_cExp0_336 : contrib0 (cExp 0) (S6.mk 6 5 8 2 1 6) = [(S6.mk 2 0 2 2 1 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 3 1 2 0 5, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_337 : contrib0 (cExp 0) (S6.mk 6 5 8 8 1 0) = [(S6.mk 2 0 2 8 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_338 : contrib0 (cExp 0) (S6.mk 6 5 14 2 1 0) = [(S6.mk 2 0 8 2 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_339 : contrib0 (cExp 0) (S6.mk 6 6 9 0 0 7) = [(S6.mk 2 1 3 0 0 7, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_340 : contrib0 (cExp 0) (S6.mk 6 6 9 6 0 1) = [(S6.mk 2 1 3 6 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_341 : contrib0 (cExp 0) (S6.mk 6 8 9 2 2 1) = [(S6.mk 2 7 3 0 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 3 2 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 2 3 1 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 6 2 2 1 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 5 2 1 0 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 7 3 0 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 8 0 0 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_342 : contrib0 (cExp 0) (S6.mk 7 0 6 1 6 8) = [(S6.mk 0 0 0 0 5 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 0 0 5 8, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_343 : contrib0 (cExp 0) (S6.mk 7 0 6 1 12 2) = [(S6.mk 0 0 0 0 11 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 0 0 11 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_344 : contrib0 (cExp 0) (S6.mk 7 0 6 7 6 2) = [(S6.mk 0 0 0 6 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 0 6 5 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_345 : contrib0 (cExp 0) (S6.mk 7 0 8 1 2 10) = [(S6.mk 0 0 2 0 1 10, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 2 0 1 10, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_346 : contrib0 (cExp 0) (S6.mk 7 0 8 1 8 4) = [(S6.mk 0 0 2 0 7 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 2 0 7 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_347 : contrib0 (cExp 0) (S6.mk 7 0 8 7 2 4) = [(S6.mk 0 0 2 6 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 2 6 1 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_348 : contrib0 (cExp 0) (S6.mk 7 0 10 1 4 6) = [(S6.mk 0 0 4 0 3 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 4 0 3 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_349 : contrib0 (cExp 0) (S6.mk 7 0 10 1 10 0) = [(S6.mk 0 0 4 0 9 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 4 0 9 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_350 : contrib0 (cExp 0) (S6.mk 7 0 10 7 4 0) = [(S6.mk 0 0 4 6 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 4 6 3 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_351 : contrib0 (cExp 0) (S6.mk 7 0 12 1 0 8) = [] := by rfl
lemma contrib0_cExp0_352 : contrib0 (cExp 0) (S6.mk 7 0 12 1 6 2) = [(S6.mk 0 0 6 0 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 6 0 5 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_353 : contrib0 (cExp 0) (S6.mk 7 0 12 7 0 2) = [] := by rfl
lemma contrib0_cExp0_354 : contrib0 (cExp 0) (S6.mk 7 0 14 1 2 4) = [(S6.mk 0 0 8 0 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 8 0 1 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_355 : contrib0 (cExp 0) (S6.mk 7 0 16 1 4 0) = [(S6.mk 0 0 10 0 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 10 0 3 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_356 : contrib0 (cExp 0) (S6.mk 7 1 9 5 1 5) = [(S6.mk 0 1 3 4 0 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 1 3 4 0 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 1 0 3 0 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_357 : contrib0 (cExp 0) (S6.mk 7 1 11 5 3 1) = [(S6.mk 0 1 5 4 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 5 3 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 5 4 2 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 5 3 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 1 2 3 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_358 : contrib0 (cExp 0) (S6.mk 7 2 6 3 2 8) = [(S6.mk 0 2 0 2 1 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 1 0 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 0 2 1 8, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 0 1 0 8, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_359 : contrib0 (cExp 0) (S6.mk 7 2 6 3 8 2) = [(S6.mk 0 2 0 2 7 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 1 6 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 0 2 7 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 0 1 6 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_360 : contrib0 (cExp 0) (S6.mk 7 2 6 9 2 2) = [(S6.mk 0 2 0 8 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 7 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 0 8 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 0 7 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_361 : contrib0 (cExp 0) (S6.mk 7 2 8 3 4 4) = [(S6.mk 0 2 2 2 3 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 2 1 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 0 1 3 3 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 2 2 3 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 2 1 2 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_362 : contrib0 (cExp 0) (S6.mk 7 2 10 3 6 0) = [(S6.mk 0 2 4 2 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 4 1 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 4 2 5 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 4 1 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_363 : contrib0 (cExp 0) (S6.mk 7 2 12 3 2 2) = [(S6.mk 0 2 6 2 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 6 1 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 0 5 3 1 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 6 2 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 6 1 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 2 3 1 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_364 : contrib0 (cExp 0) (S6.mk 7 3 7 1 1 9) = [(S6.mk 0 3 1 0 0 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 1 0 8, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 1 0 0 9, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_365 : contrib0 (cExp 0) (S6.mk 7 3 9 1 3 5) = [(S6.mk 0 3 3 0 2 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 2 1 2 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 2 0 1 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 3 0 2 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_366 : contrib0 (cExp 0) (S6.mk 7 3 11 1 5 1) = [(S6.mk 0 3 5 0 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 4 1 4 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 4 0 3 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 5 0 4 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_367 : contrib0 (cExp 0) (S6.mk 7 3 13 1 1 3) = [(S6.mk 0 3 7 0 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 6 1 0 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 7 0 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_368 : contrib0 (cExp 0) (S6.mk 7 4 6 5 4 2) = [(S6.mk 0 4 0 4 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 0 3 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 0 4 3 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 3 0 3 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_369 : contrib0 (cExp 0) (S6.mk 7 4 10 5 2 0) = [(S6.mk 0 4 4 4 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 4 3 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 4 4 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 3 4 3 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_370 : contrib0 (cExp 0) (S6.mk 7 5 11 3 1 1) = [(S6.mk 0 5 5 2 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 5 3 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 4 3 0 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 5 5 2 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 5 2 1 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_371 : contrib0 (cExp 0) (S6.mk 7 6 6 1 6 2) = [(S6.mk 0 6 0 0 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 1 6 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 0 0 5 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 6 0 0 5 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_372 : contrib0 (cExp 0) (S6.mk 7 6 8 1 2 4) = [(S6.mk 0 6 2 0 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 2 1 2 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 2 0 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 4 1 1 1 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 3 1 0 0 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 6 2 0 1 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_373 : contrib0 (cExp 0) (S6.mk 8 0 7 2 4 7) = [(S6.mk 1 0 1 1 3 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 1 1 3 7, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_374 : contrib0 (cExp 0) (S6.mk 8 0 7 2 10 1) = [(S6.mk 1 0 1 1 9 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 1 1 9 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_375 : contrib0 (cExp 0) (S6.mk 8 0 7 8 4 1) = [(S6.mk 1 0 1 7 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 1 7 3 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_376 : contrib0 (cExp 0) (S6.mk 8 1 6 6 1 6) = [(S6.mk 1 1 0 5 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 1 0 5 0 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_377 : contrib0 (cExp 0) (S6.mk 8 1 6 6 7 0) = [(S6.mk 1 1 0 5 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 0 4 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 0 5 6 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 0 0 4 5 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_378 : contrib0 (cExp 0) (S6.mk 8 1 6 12 1 0) = [(S6.mk 1 1 0 11 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 1 0 11 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_379 : contrib0 (cExp 0) (S6.mk 8 1 8 6 3 2) = [(S6.mk 1 1 2 5 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 2 4 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 2 5 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 0 2 4 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_380 : contrib0 (cExp 0) (S6.mk 8 1 12 6 1 0) = [(S6.mk 1 1 6 5 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 1 6 5 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_381 : contrib0 (cExp 0) (S6.mk 8 3 6 2 3 6) = [(S6.mk 1 3 0 1 2 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 0 0 1 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 0 1 2 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 2 0 0 1 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_382 : contrib0 (cExp 0) (S6.mk 8 3 6 2 9 0) = [(S6.mk 1 3 0 1 8 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 0 0 7 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 0 1 8 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 2 0 0 7 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_383 : contrib0 (cExp 0) (S6.mk 8 3 6 8 3 0) = [(S6.mk 1 3 0 7 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 0 6 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 0 7 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 2 0 6 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_384 : contrib0 (cExp 0) (S6.mk 8 5 6 4 5 0) = [(S6.mk 1 5 0 3 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 4 0 2 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 0 0 4 5 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 5 0 3 4 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 4 0 2 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_385 : contrib0 (cExp 0) (S6.mk 8 5 8 4 1 2) = [(S6.mk 1 5 2 3 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 2 4 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 1 4 0 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 5 2 3 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_386 : contrib0 (cExp 0) (S6.mk 10 0 7 4 4 3) = [(S6.mk 3 0 1 3 3 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 1 3 3 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_387 : contrib0 (cExp 0) (S6.mk 10 0 9 4 0 5) = [] := by rfl
lemma contrib0_cExp0_388 : contrib0 (cExp 0) (S6.mk 10 0 11 4 2 1) = [(S6.mk 3 0 5 3 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 5 3 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 8 0 2 2 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_389 : contrib0 (cExp 0) (S6.mk 10 1 6 2 1 8) = [(S6.mk 3 1 0 1 0 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 1 0 8, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_390 : contrib0 (cExp 0) (S6.mk 10 1 6 2 7 2) = [(S6.mk 3 1 0 1 6 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 0 0 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 1 0 1 6 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 0 0 0 5 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_391 : contrib0 (cExp 0) (S6.mk 10 1 6 8 1 2) = [(S6.mk 3 1 0 7 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 0 7 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_392 : contrib0 (cExp 0) (S6.mk 10 1 8 2 3 4) = [(S6.mk 3 1 2 1 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 2 0 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 1 2 1 2 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 0 2 0 1 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_393 : contrib0 (cExp 0) (S6.mk 10 1 10 2 5 0) = [(S6.mk 3 1 4 1 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 4 0 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 1 4 1 4 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 0 4 0 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_394 : contrib0 (cExp 0) (S6.mk 10 1 12 2 1 2) = [(S6.mk 3 1 6 1 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 6 1 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 8 1 3 0 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_395 : contrib0 (cExp 0) (S6.mk 10 2 7 0 0 9) = [] := by rfl
lemma contrib0_cExp0_396 : contrib0 (cExp 0) (S6.mk 10 2 7 0 6 3) = [(S6.mk 6 0 0 0 5 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_397 : contrib0 (cExp 0) (S6.mk 10 2 7 6 0 3) = [] := by rfl
lemma contrib0_cExp0_398 : contrib0 (cExp 0) (S6.mk 10 2 9 0 2 5) = [(S6.mk 6 0 2 0 1 4, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_399 : contrib0 (cExp 0) (S6.mk 10 2 11 0 4 1) = [(S6.mk 6 0 4 0 3 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_400 : contrib0 (cExp 0) (S6.mk 10 3 6 4 3 2) = [(S6.mk 3 3 0 3 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 0 2 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 3 0 3 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 2 0 2 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_401 : contrib0 (cExp 0) (S6.mk 10 3 10 4 1 0) = [(S6.mk 3 3 4 3 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 4 3 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_402 : contrib0 (cExp 0) (S6.mk 10 4 7 2 2 3) = [(S6.mk 3 4 1 1 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 3 1 0 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 6 2 0 2 1 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 1 0 1 0 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 4 1 1 1 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 3 1 0 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_403 : contrib0 (cExp 0) (S6.mk 10 4 11 2 0 1) = [] := by rfl
lemma contrib0_cExp0_404 : contrib0 (cExp 0) (S6.mk 10 5 6 0 5 2) = [(S6.mk 6 0 0 0 5 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_405 : contrib0 (cExp 0) (S6.mk 10 5 8 0 1 4) = [(S6.mk 6 0 2 0 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 3 1 0 0 3, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_406 : contrib0 (cExp 0) (S6.mk 10 5 10 0 3 0) = [(S6.mk 6 0 4 0 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_407 : contrib0 (cExp 0) (S6.mk 10 7 6 2 1 2) = [(S6.mk 3 7 0 1 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 0 2 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 1 0 1 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 7 0 1 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_408 : contrib0 (cExp 0) (S6.mk 10 8 7 0 0 3) = [(S6.mk 6 3 1 0 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_409 : contrib0 (cExp 0) (S6.mk 11 0 6 5 0 6) = [] := by rfl
lemma contrib0_cExp0_410 : contrib0 (cExp 0) (S6.mk 11 0 6 5 6 0) = [(S6.mk 4 0 0 4 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 0 4 5 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_411 : contrib0 (cExp 0) (S6.mk 11 0 6 11 0 0) = [] := by rfl
lemma contrib0_cExp0_412 : contrib0 (cExp 0) (S6.mk 11 1 7 3 5 1) = [(S6.mk 4 1 1 2 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 1 1 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 1 1 2 4 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 0 1 1 3 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_413 : contrib0 (cExp 0) (S6.mk 11 1 9 3 1 3) = [(S6.mk 4 1 3 2 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 3 2 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 9 1 0 1 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_414 : contrib0 (cExp 0) (S6.mk 11 2 6 1 2 6) = [(S6.mk 4 2 0 0 1 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 0 0 1 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_415 : contrib0 (cExp 0) (S6.mk 11 2 6 1 8 0) = [(S6.mk 4 2 0 0 7 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 0 0 7 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_416 : contrib0 (cExp 0) (S6.mk 11 2 6 7 2 0) = [(S6.mk 4 2 0 6 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 1 0 5 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 2 0 6 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 1 0 5 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_417 : contrib0 (cExp 0) (S6.mk 11 2 8 1 4 2) = [(S6.mk 4 2 2 0 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 1 1 3 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 2 0 3 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_418 : contrib0 (cExp 0) (S6.mk 11 2 10 1 0 4) = [] := by rfl
lemma contrib0_cExp0_419 : contrib0 (cExp 0) (S6.mk 11 2 12 1 2 0) = [(S6.mk 4 2 6 0 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 6 0 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_420 : contrib0 (cExp 0) (S6.mk 11 3 7 5 1 1) = [(S6.mk 4 3 1 4 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 1 0 5 0 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 1 4 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_421 : contrib0 (cExp 0) (S6.mk 11 4 8 3 0 2) = [] := by rfl
lemma contrib0_cExp0_422 : contrib0 (cExp 0) (S6.mk 11 5 7 1 3 1) = [(S6.mk 4 5 1 0 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 1 1 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 3 0 1 2 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 2 0 0 1 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 5 1 0 2 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_423 : contrib0 (cExp 0) (S6.mk 11 6 6 5 0 0) = [(S6.mk 7 1 0 5 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_424 : contrib0 (cExp 0) (S6.mk 11 8 6 1 2 0) = [(S6.mk 4 8 0 0 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 3 0 1 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 2 0 0 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 8 0 0 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_425 : contrib0 (cExp 0) (S6.mk 12 0 1 0 4 11) = [] := by rfl
lemma contrib0_cExp0_426 : contrib0 (cExp 0) (S6.mk 12 0 1 0 10 5) = [] := by rfl
lemma contrib0_cExp0_427 : contrib0 (cExp 0) (S6.mk 12 0 1 6 4 5) = [] := by rfl
lemma contrib0_cExp0_428 : contrib0 (cExp 0) (S6.mk 12 0 3 0 0 13) = [] := by rfl
lemma contrib0_cExp0_429 : contrib0 (cExp 0) (S6.mk 12 0 3 0 6 7) = [] := by rfl
lemma contrib0_cExp0_430 : contrib0 (cExp 0) (S6.mk 12 0 3 0 12 1) = [] := by rfl
lemma contrib0_cExp0_431 : contrib0 (cExp 0) (S6.mk 12 0 3 6 0 7) = [] := by rfl
lemma contrib0_cExp0_432 : contrib0 (cExp 0) (S6.mk 12 0 3 6 6 1) = [] := by rfl
lemma contrib0_cExp0_433 : contrib0 (cExp 0) (S6.mk 12 0 3 12 0 1) = [] := by rfl
lemma contrib0_cExp0_434 : contrib0 (cExp 0) (S6.mk 12 0 5 0 2 9) = [] := by rfl
lemma contrib0_cExp0_435 : contrib0 (cExp 0) (S6.mk 12 0 5 0 8 3) = [] := by rfl
lemma contrib0_cExp0_436 : contrib0 (cExp 0) (S6.mk 12 0 5 6 2 3) = [] := by rfl
lemma contrib0_cExp0_437 : contrib0 (cExp 0) (S6.mk 12 0 7 0 4 5) = [] := by rfl
lemma contrib0_cExp0_438 : contrib0 (cExp 0) (S6.mk 12 0 9 0 0 7) = [] := by rfl
lemma contrib0_cExp0_439 : contrib0 (cExp 0) (S6.mk 12 0 9 0 6 1) = [] := by rfl
lemma contrib0_cExp0_440 : contrib0 (cExp 0) (S6.mk 12 0 9 6 0 1) = [] := by rfl
lemma contrib0_cExp0_441 : contrib0 (cExp 0) (S6.mk 12 0 11 0 2 3) = [] := by rfl
lemma contrib0_cExp0_442 : contrib0 (cExp 0) (S6.mk 12 0 15 0 0 1) = [] := by rfl
lemma contrib0_cExp0_443 : contrib0 (cExp 0) (S6.mk 12 1 0 4 1 10) = [] := by rfl
lemma contrib0_cExp0_444 : contrib0 (cExp 0) (S6.mk 12 1 0 4 7 4) = [] := by rfl
lemma contrib0_cExp0_445 : contrib0 (cExp 0) (S6.mk 12 1 2 4 3 6) = [] := by rfl
lemma contrib0_cExp0_446 : contrib0 (cExp 0) (S6.mk 12 1 2 4 9 0) = [] := by rfl
lemma contrib0_cExp0_447 : contrib0 (cExp 0) (S6.mk 12 1 2 10 3 0) = [] := by rfl
lemma contrib0_cExp0_448 : contrib0 (cExp 0) (S6.mk 12 1 4 4 5 2) = [] := by rfl
lemma contrib0_cExp0_449 : contrib0 (cExp 0) (S6.mk 12 1 6 4 1 4) = [(S6.mk 5 1 0 3 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 1 0 3 0 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_450 : contrib0 (cExp 0) (S6.mk 12 1 8 4 3 0) = [(S6.mk 5 1 2 3 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 2 2 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 5 1 2 3 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 8 0 2 2 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_451 : contrib0 (cExp 0) (S6.mk 12 2 1 2 0 11) = [] := by rfl
lemma contrib0_cExp0_452 : contrib0 (cExp 0) (S6.mk 12 2 3 2 2 7) = [] := by rfl
lemma contrib0_cExp0_453 : contrib0 (cExp 0) (S6.mk 12 2 3 2 8 1) = [] := by rfl
lemma contrib0_cExp0_454 : contrib0 (cExp 0) (S6.mk 12 2 3 8 2 1) = [] := by rfl
lemma contrib0_cExp0_455 : contrib0 (cExp 0) (S6.mk 12 2 5 2 4 3) = [] := by rfl
lemma contrib0_cExp0_456 : contrib0 (cExp 0) (S6.mk 12 2 9 2 2 1) = [(S6.mk 5 2 3 1 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 1 3 0 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 8 0 2 2 1 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 2 3 1 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 8 1 3 0 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 10 2 0 0 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_457 : contrib0 (cExp 0) (S6.mk 12 3 0 0 3 10) = [] := by rfl
lemma contrib0_cExp0_458 : contrib0 (cExp 0) (S6.mk 12 3 0 0 9 4) = [] := by rfl
lemma contrib0_cExp0_459 : contrib0 (cExp 0) (S6.mk 12 3 0 6 3 4) = [] := by rfl
lemma contrib0_cExp0_460 : contrib0 (cExp 0) (S6.mk 12 3 2 0 5 6) = [] := by rfl
lemma contrib0_cExp0_461 : contrib0 (cExp 0) (S6.mk 12 3 2 0 11 0) = [] := by rfl
lemma contrib0_cExp0_462 : contrib0 (cExp 0) (S6.mk 12 3 2 6 5 0) = [] := by rfl
lemma contrib0_cExp0_463 : contrib0 (cExp 0) (S6.mk 12 3 4 0 1 8) = [] := by rfl
lemma contrib0_cExp0_464 : contrib0 (cExp 0) (S6.mk 12 3 4 0 7 2) = [] := by rfl
lemma contrib0_cExp0_465 : contrib0 (cExp 0) (S6.mk 12 3 4 6 1 2) = [] := by rfl
lemma contrib0_cExp0_466 : contrib0 (cExp 0) (S6.mk 12 3 6 0 3 4) = [] := by rfl
lemma contrib0_cExp0_467 : contrib0 (cExp 0) (S6.mk 12 3 8 0 5 0) = [] := by rfl
lemma contrib0_cExp0_468 : contrib0 (cExp 0) (S6.mk 12 3 10 0 1 2) = [(S6.mk 8 1 3 0 0 1, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_469 : contrib0 (cExp 0) (S6.mk 12 4 1 4 2 5) = [] := by rfl
lemma contrib0_cExp0_470 : contrib0 (cExp 0) (S6.mk 12 4 3 4 4 1) = [] := by rfl
lemma contrib0_cExp0_471 : contrib0 (cExp 0) (S6.mk 12 4 5 4 0 3) = [] := by rfl
lemma contrib0_cExp0_472 : contrib0 (cExp 0) (S6.mk 12 5 0 2 5 4) = [] := by rfl
lemma contrib0_cExp0_473 : contrib0 (cExp 0) (S6.mk 12 5 2 2 1 6) = [] := by rfl
lemma contrib0_cExp0_474 : contrib0 (cExp 0) (S6.mk 12 5 2 2 7 0) = [] := by rfl
lemma contrib0_cExp0_475 : contrib0 (cExp 0) (S6.mk 12 5 2 8 1 0) = [] := by rfl
lemma contrib0_cExp0_476 : contrib0 (cExp 0) (S6.mk 12 5 4 2 3 2) = [] := by rfl
lemma contrib0_cExp0_477 : contrib0 (cExp 0) (S6.mk 12 5 8 2 1 0) = [(S6.mk 5 5 2 1 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 2 2 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 5 2 1 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_478 : contrib0 (cExp 0) (S6.mk 12 6 1 0 4 5) = [] := by rfl
lemma contrib0_cExp0_479 : contrib0 (cExp 0) (S6.mk 12 6 3 0 0 7) = [] := by rfl
lemma contrib0_cExp0_480 : contrib0 (cExp 0) (S6.mk 12 6 3 0 6 1) = [] := by rfl
lemma contrib0_cExp0_481 : contrib0 (cExp 0) (S6.mk 12 6 3 6 0 1) = [] := by rfl
lemma contrib0_cExp0_482 : contrib0 (cExp 0) (S6.mk 12 6 5 0 2 3) = [] := by rfl
lemma contrib0_cExp0_483 : contrib0 (cExp 0) (S6.mk 12 6 9 0 0 1) = [(S6.mk 8 1 3 0 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_484 : contrib0 (cExp 0) (S6.mk 12 7 0 4 1 4) = [] := by rfl
lemma contrib0_cExp0_485 : contrib0 (cExp 0) (S6.mk 12 7 2 4 3 0) = [] := by rfl
lemma contrib0_cExp0_486 : contrib0 (cExp 0) (S6.mk 12 8 1 2 0 5) = [] := by rfl
lemma contrib0_cExp0_487 : contrib0 (cExp 0) (S6.mk 12 8 3 2 2 1) = [] := by rfl
lemma contrib0_cExp0_488 : contrib0 (cExp 0) (S6.mk 12 9 0 0 3 4) = [] := by rfl
lemma contrib0_cExp0_489 : contrib0 (cExp 0) (S6.mk 12 9 2 0 5 0) = [] := by rfl
lemma contrib0_cExp0_490 : contrib0 (cExp 0) (S6.mk 12 9 4 0 1 2) = [] := by rfl
lemma contrib0_cExp0_491 : contrib0 (cExp 0) (S6.mk 12 11 2 2 1 0) = [] := by rfl
lemma contrib0_cExp0_492 : contrib0 (cExp 0) (S6.mk 12 12 3 0 0 1) = [] := by rfl
lemma contrib0_cExp0_493 : contrib0 (cExp 0) (S6.mk 13 0 0 1 6 8) = [] := by rfl
lemma contrib0_cExp0_494 : contrib0 (cExp 0) (S6.mk 13 0 0 1 12 2) = [] := by rfl
lemma contrib0_cExp0_495 : contrib0 (cExp 0) (S6.mk 13 0 0 7 0 8) = [] := by rfl
lemma contrib0_cExp0_496 : contrib0 (cExp 0) (S6.mk 13 0 0 7 6 2) = [] := by rfl
lemma contrib0_cExp0_497 : contrib0 (cExp 0) (S6.mk 13 0 2 1 2 10) = [] := by rfl
lemma contrib0_cExp0_498 : contrib0 (cExp 0) (S6.mk 13 0 2 1 8 4) = [] := by rfl
lemma contrib0_cExp0_499 : contrib0 (cExp 0) (S6.mk 13 0 2 7 2 4) = [] := by rfl
lemma contrib0_cExp0_500 : contrib0 (cExp 0) (S6.mk 13 0 4 1 4 6) = [] := by rfl
lemma contrib0_cExp0_501 : contrib0 (cExp 0) (S6.mk 13 0 4 1 10 0) = [] := by rfl
lemma contrib0_cExp0_502 : contrib0 (cExp 0) (S6.mk 13 0 4 7 4 0) = [] := by rfl
lemma contrib0_cExp0_503 : contrib0 (cExp 0) (S6.mk 13 0 6 1 0 8) = [] := by rfl
lemma contrib0_cExp0_504 : contrib0 (cExp 0) (S6.mk 13 0 6 1 6 2) = [(S6.mk 6 0 0 0 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 0 0 5 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_505 : contrib0 (cExp 0) (S6.mk 13 0 6 7 0 2) = [] := by rfl
lemma contrib0_cExp0_506 : contrib0 (cExp 0) (S6.mk 13 0 8 1 2 4) = [(S6.mk 6 0 2 0 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 2 0 1 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_507 : contrib0 (cExp 0) (S6.mk 13 0 10 1 4 0) = [(S6.mk 6 0 4 0 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 4 0 3 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_508 : contrib0 (cExp 0) (S6.mk 13 0 12 1 0 2) = [] := by rfl
lemma contrib0_cExp0_509 : contrib0 (cExp 0) (S6.mk 13 1 1 5 5 3) = [] := by rfl
lemma contrib0_cExp0_510 : contrib0 (cExp 0) (S6.mk 13 1 3 5 1 5) = [] := by rfl
lemma contrib0_cExp0_511 : contrib0 (cExp 0) (S6.mk 13 1 5 5 3 1) = [] := by rfl
lemma contrib0_cExp0_512 : contrib0 (cExp 0) (S6.mk 13 2 0 3 2 8) = [] := by rfl
lemma contrib0_cExp0_513 : contrib0 (cExp 0) (S6.mk 13 2 0 3 8 2) = [] := by rfl
lemma contrib0_cExp0_514 : contrib0 (cExp 0) (S6.mk 13 2 0 9 2 2) = [] := by rfl
lemma contrib0_cExp0_515 : contrib0 (cExp 0) (S6.mk 13 2 2 3 4 4) = [] := by rfl
lemma contrib0_cExp0_516 : contrib0 (cExp 0) (S6.mk 13 2 4 3 0 6) = [] := by rfl
lemma contrib0_cExp0_517 : contrib0 (cExp 0) (S6.mk 13 2 4 3 6 0) = [] := by rfl
lemma contrib0_cExp0_518 : contrib0 (cExp 0) (S6.mk 13 2 4 9 0 0) = [] := by rfl
lemma contrib0_cExp0_519 : contrib0 (cExp 0) (S6.mk 13 2 6 3 2 2) = [(S6.mk 6 2 0 2 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 1 0 1 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 6 2 0 2 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 9 1 0 1 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_520 : contrib0 (cExp 0) (S6.mk 13 2 10 3 0 0) = [] := by rfl
lemma contrib0_cExp0_521 : contrib0 (cExp 0) (S6.mk 13 3 1 1 1 9) = [] := by rfl
lemma contrib0_cExp0_522 : contrib0 (cExp 0) (S6.mk 13 3 1 1 7 3) = [] := by rfl
lemma contrib0_cExp0_523 : contrib0 (cExp 0) (S6.mk 13 3 1 7 1 3) = [] := by rfl
lemma contrib0_cExp0_524 : contrib0 (cExp 0) (S6.mk 13 3 3 1 3 5) = [] := by rfl
lemma contrib0_cExp0_525 : contrib0 (cExp 0) (S6.mk 13 3 5 1 5 1) = [] := by rfl
lemma contrib0_cExp0_526 : contrib0 (cExp 0) (S6.mk 13 3 7 1 1 3) = [(S6.mk 6 3 1 0 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 1 0 1 0 2, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 3 1 0 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_527 : contrib0 (cExp 0) (S6.mk 13 4 0 5 4 2) = [] := by rfl
lemma contrib0_cExp0_528 : contrib0 (cExp 0) (S6.mk 13 4 2 5 0 4) = [] := by rfl
lemma contrib0_cExp0_529 : contrib0 (cExp 0) (S6.mk 13 4 4 5 2 0) = [] := by rfl
lemma contrib0_cExp0_530 : contrib0 (cExp 0) (S6.mk 13 5 1 3 3 3) = [] := by rfl
lemma contrib0_cExp0_531 : contrib0 (cExp 0) (S6.mk 13 5 5 3 1 1) = [] := by rfl
lemma contrib0_cExp0_532 : contrib0 (cExp 0) (S6.mk 13 6 0 1 0 8) = [] := by rfl
lemma contrib0_cExp0_533 : contrib0 (cExp 0) (S6.mk 13 6 0 1 6 2) = [] := by rfl
lemma contrib0_cExp0_534 : contrib0 (cExp 0) (S6.mk 13 6 0 7 0 2) = [] := by rfl
lemma contrib0_cExp0_535 : contrib0 (cExp 0) (S6.mk 13 6 2 1 2 4) = [] := by rfl
lemma contrib0_cExp0_536 : contrib0 (cExp 0) (S6.mk 13 6 4 1 4 0) = [] := by rfl
lemma contrib0_cExp0_537 : contrib0 (cExp 0) (S6.mk 13 6 6 1 0 2) = [(S6.mk 9 1 0 1 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_538 : contrib0 (cExp 0) (S6.mk 13 8 0 3 2 2) = [] := by rfl
lemma contrib0_cExp0_539 : contrib0 (cExp 0) (S6.mk 13 8 4 3 0 0) = [] := by rfl
lemma contrib0_cExp0_540 : contrib0 (cExp 0) (S6.mk 13 9 1 1 1 3) = [] := by rfl
lemma contrib0_cExp0_541 : contrib0 (cExp 0) (S6.mk 13 12 0 1 0 2) = [] := by rfl
lemma contrib0_cExp0_542 : contrib0 (cExp 0) (S6.mk 14 0 1 2 4 7) = [] := by rfl
lemma contrib0_cExp0_543 : contrib0 (cExp 0) (S6.mk 14 0 1 2 10 1) = [] := by rfl
lemma contrib0_cExp0_544 : contrib0 (cExp 0) (S6.mk 14 0 1 8 4 1) = [] := by rfl
lemma contrib0_cExp0_545 : contrib0 (cExp 0) (S6.mk 14 0 3 2 0 9) = [] := by rfl
lemma contrib0_cExp0_546 : contrib0 (cExp 0) (S6.mk 14 0 3 2 6 3) = [] := by rfl
lemma contrib0_cExp0_547 : contrib0 (cExp 0) (S6.mk 14 0 3 8 0 3) = [] := by rfl
lemma contrib0_cExp0_548 : contrib0 (cExp 0) (S6.mk 14 0 5 2 2 5) = [] := by rfl
lemma contrib0_cExp0_549 : contrib0 (cExp 0) (S6.mk 14 0 7 2 4 1) = [(S6.mk 7 0 1 1 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 1 1 3 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_550 : contrib0 (cExp 0) (S6.mk 14 0 9 2 0 3) = [] := by rfl
lemma contrib0_cExp0_551 : contrib0 (cExp 0) (S6.mk 14 1 0 0 1 12) = [] := by rfl
lemma contrib0_cExp0_552 : contrib0 (cExp 0) (S6.mk 14 1 0 0 7 6) = [] := by rfl
lemma contrib0_cExp0_553 : contrib0 (cExp 0) (S6.mk 14 1 0 0 13 0) = [] := by rfl
lemma contrib0_cExp0_554 : contrib0 (cExp 0) (S6.mk 14 1 0 6 1 6) = [] := by rfl
lemma contrib0_cExp0_555 : contrib0 (cExp 0) (S6.mk 14 1 0 6 7 0) = [] := by rfl
lemma contrib0_cExp0_556 : contrib0 (cExp 0) (S6.mk 14 1 0 12 1 0) = [] := by rfl
lemma contrib0_cExp0_557 : contrib0 (cExp 0) (S6.mk 14 1 2 0 3 8) = [] := by rfl
lemma contrib0_cExp0_558 : contrib0 (cExp 0) (S6.mk 14 1 2 0 9 2) = [] := by rfl
lemma contrib0_cExp0_559 : contrib0 (cExp 0) (S6.mk 14 1 2 6 3 2) = [] := by rfl
lemma contrib0_cExp0_560 : contrib0 (cExp 0) (S6.mk 14 1 4 0 5 4) = [] := by rfl
lemma contrib0_cExp0_561 : contrib0 (cExp 0) (S6.mk 14 1 6 0 1 6) = [] := by rfl
lemma contrib0_cExp0_562 : contrib0 (cExp 0) (S6.mk 14 1 6 0 7 0) = [] := by rfl
lemma contrib0_cExp0_563 : contrib0 (cExp 0) (S6.mk 14 1 6 6 1 0) = [(S6.mk 7 1 0 5 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 1 0 5 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_564 : contrib0 (cExp 0) (S6.mk 14 1 8 0 3 2) = [] := by rfl
lemma contrib0_cExp0_565 : contrib0 (cExp 0) (S6.mk 14 1 12 0 1 0) = [] := by rfl
lemma contrib0_cExp0_566 : contrib0 (cExp 0) (S6.mk 14 2 1 4 0 7) = [] := by rfl
lemma contrib0_cExp0_567 : contrib0 (cExp 0) (S6.mk 14 2 1 4 6 1) = [] := by rfl
lemma contrib0_cExp0_568 : contrib0 (cExp 0) (S6.mk 14 2 1 10 0 1) = [] := by rfl
lemma contrib0_cExp0_569 : contrib0 (cExp 0) (S6.mk 14 2 3 4 2 3) = [] := by rfl
lemma contrib0_cExp0_570 : contrib0 (cExp 0) (S6.mk 14 2 7 4 0 1) = [] := by rfl
lemma contrib0_cExp0_571 : contrib0 (cExp 0) (S6.mk 14 3 0 2 3 6) = [] := by rfl
lemma contrib0_cExp0_572 : contrib0 (cExp 0) (S6.mk 14 3 0 2 9 0) = [] := by rfl
lemma contrib0_cExp0_573 : contrib0 (cExp 0) (S6.mk 14 3 0 8 3 0) = [] := by rfl
lemma contrib0_cExp0_574 : contrib0 (cExp 0) (S6.mk 14 3 2 2 5 2) = [] := by rfl
lemma contrib0_cExp0_575 : contrib0 (cExp 0) (S6.mk 14 3 4 2 1 4) = [] := by rfl
lemma contrib0_cExp0_576 : contrib0 (cExp 0) (S6.mk 14 3 6 2 3 0) = [(S6.mk 7 3 0 1 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 2 0 0 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 7 3 0 1 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 10 2 0 0 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_577 : contrib0 (cExp 0) (S6.mk 14 4 1 0 2 7) = [] := by rfl
lemma contrib0_cExp0_578 : contrib0 (cExp 0) (S6.mk 14 4 1 0 8 1) = [] := by rfl
lemma contrib0_cExp0_579 : contrib0 (cExp 0) (S6.mk 14 4 1 6 2 1) = [] := by rfl
lemma contrib0_cExp0_580 : contrib0 (cExp 0) (S6.mk 14 4 3 0 4 3) = [] := by rfl
lemma contrib0_cExp0_581 : contrib0 (cExp 0) (S6.mk 14 4 5 0 0 5) = [] := by rfl
lemma contrib0_cExp0_582 : contrib0 (cExp 0) (S6.mk 14 4 7 0 2 1) = [(S6.mk 10 2 0 0 1 0, (((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_583 : contrib0 (cExp 0) (S6.mk 14 5 0 4 5 0) = [] := by rfl
lemma contrib0_cExp0_584 : contrib0 (cExp 0) (S6.mk 14 5 2 4 1 2) = [] := by rfl
lemma contrib0_cExp0_585 : contrib0 (cExp 0) (S6.mk 14 6 1 2 4 1) = [] := by rfl
lemma contrib0_cExp0_586 : contrib0 (cExp 0) (S6.mk 14 6 3 2 0 3) = [] := by rfl
lemma contrib0_cExp0_587 : contrib0 (cExp 0) (S6.mk 14 7 0 0 1 6) = [] := by rfl
lemma contrib0_cExp0_588 : contrib0 (cExp 0) (S6.mk 14 7 0 0 7 0) = [] := by rfl
lemma contrib0_cExp0_589 : contrib0 (cExp 0) (S6.mk 14 7 0 6 1 0) = [] := by rfl
lemma contrib0_cExp0_590 : contrib0 (cExp 0) (S6.mk 14 7 2 0 3 2) = [] := by rfl
lemma contrib0_cExp0_591 : contrib0 (cExp 0) (S6.mk 14 7 6 0 1 0) = [(S6.mk 10 2 0 0 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp0_592 : contrib0 (cExp 0) (S6.mk 14 8 1 4 0 1) = [] := by rfl
lemma contrib0_cExp0_593 : contrib0 (cExp 0) (S6.mk 14 9 0 2 3 0) = [] := by rfl
lemma contrib0_cExp0_594 : contrib0 (cExp 0) (S6.mk 14 10 1 0 2 1) = [] := by rfl
lemma contrib0_cExp0_595 : contrib0 (cExp 0) (S6.mk 14 13 0 0 1 0) = [] := by rfl
lemma contrib0_cExp0_596 : contrib0 (cExp 0) (S6.mk 15 0 0 3 0 10) = [] := by rfl
lemma contrib0_cExp0_597 : contrib0 (cExp 0) (S6.mk 15 0 0 3 6 4) = [] := by rfl
lemma contrib0_cExp0_598 : contrib0 (cExp 0) (S6.mk 15 0 2 3 2 6) = [] := by rfl
lemma contrib0_cExp0_599 : contrib0 (cExp 0) (S6.mk 15 0 2 3 8 0) = [] := by rfl
lemma contrib0_cExp0_600 : contrib0 (cExp 0) (S6.mk 15 0 2 9 2 0) = [] := by rfl
lemma contrib0_cExp0_601 : contrib0 (cExp 0) (S6.mk 15 0 4 3 4 2) = [] := by rfl
lemma contrib0_cExp0_602 : contrib0 (cExp 0) (S6.mk 15 0 6 3 0 4) = [] := by rfl
lemma contrib0_cExp0_603 : contrib0 (cExp 0) (S6.mk 15 0 8 3 2 0) = [(S6.mk 8 0 2 2 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 2 2 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_604 : contrib0 (cExp 0) (S6.mk 15 1 1 1 5 5) = [] := by rfl
lemma contrib0_cExp0_605 : contrib0 (cExp 0) (S6.mk 15 1 3 1 1 7) = [] := by rfl
lemma contrib0_cExp0_606 : contrib0 (cExp 0) (S6.mk 15 1 3 1 7 1) = [] := by rfl
lemma contrib0_cExp0_607 : contrib0 (cExp 0) (S6.mk 15 1 3 7 1 1) = [] := by rfl
lemma contrib0_cExp0_608 : contrib0 (cExp 0) (S6.mk 15 1 5 1 3 3) = [] := by rfl
lemma contrib0_cExp0_609 : contrib0 (cExp 0) (S6.mk 15 1 9 1 1 1) = [(S6.mk 8 1 3 0 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 1 3 0 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_610 : contrib0 (cExp 0) (S6.mk 15 2 0 5 2 4) = [] := by rfl
lemma contrib0_cExp0_611 : contrib0 (cExp 0) (S6.mk 15 2 2 5 4 0) = [] := by rfl
lemma contrib0_cExp0_612 : contrib0 (cExp 0) (S6.mk 15 2 4 5 0 2) = [] := by rfl
lemma contrib0_cExp0_613 : contrib0 (cExp 0) (S6.mk 15 3 1 3 1 5) = [] := by rfl
lemma contrib0_cExp0_614 : contrib0 (cExp 0) (S6.mk 15 3 3 3 3 1) = [] := by rfl
lemma contrib0_cExp0_615 : contrib0 (cExp 0) (S6.mk 15 4 0 1 4 4) = [] := by rfl
lemma contrib0_cExp0_616 : contrib0 (cExp 0) (S6.mk 15 4 2 1 0 6) = [] := by rfl
lemma contrib0_cExp0_617 : contrib0 (cExp 0) (S6.mk 15 4 2 1 6 0) = [] := by rfl
lemma contrib0_cExp0_618 : contrib0 (cExp 0) (S6.mk 15 4 2 7 0 0) = [] := by rfl
lemma contrib0_cExp0_619 : contrib0 (cExp 0) (S6.mk 15 4 4 1 2 2) = [] := by rfl
lemma contrib0_cExp0_620 : contrib0 (cExp 0) (S6.mk 15 4 8 1 0 0) = [] := by rfl
lemma contrib0_cExp0_621 : contrib0 (cExp 0) (S6.mk 15 6 0 3 0 4) = [] := by rfl
lemma contrib0_cExp0_622 : contrib0 (cExp 0) (S6.mk 15 6 2 3 2 0) = [] := by rfl
lemma contrib0_cExp0_623 : contrib0 (cExp 0) (S6.mk 15 7 3 1 1 1) = [] := by rfl
lemma contrib0_cExp0_624 : contrib0 (cExp 0) (S6.mk 15 10 2 1 0 0) = [] := by rfl
lemma contrib0_cExp0_625 : contrib0 (cExp 0) (S6.mk 16 0 1 4 4 3) = [] := by rfl
lemma contrib0_cExp0_626 : contrib0 (cExp 0) (S6.mk 16 0 3 4 0 5) = [] := by rfl
lemma contrib0_cExp0_627 : contrib0 (cExp 0) (S6.mk 16 0 5 4 2 1) = [] := by rfl
lemma contrib0_cExp0_628 : contrib0 (cExp 0) (S6.mk 16 1 0 2 1 8) = [] := by rfl
lemma contrib0_cExp0_629 : contrib0 (cExp 0) (S6.mk 16 1 0 2 7 2) = [] := by rfl
lemma contrib0_cExp0_630 : contrib0 (cExp 0) (S6.mk 16 1 0 8 1 2) = [] := by rfl
lemma contrib0_cExp0_631 : contrib0 (cExp 0) (S6.mk 16 1 2 2 3 4) = [] := by rfl
lemma contrib0_cExp0_632 : contrib0 (cExp 0) (S6.mk 16 1 4 2 5 0) = [] := by rfl
lemma contrib0_cExp0_633 : contrib0 (cExp 0) (S6.mk 16 1 6 2 1 2) = [(S6.mk 9 1 0 1 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 1 0 1 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_634 : contrib0 (cExp 0) (S6.mk 16 2 1 0 0 9) = [] := by rfl
lemma contrib0_cExp0_635 : contrib0 (cExp 0) (S6.mk 16 2 1 0 6 3) = [] := by rfl
lemma contrib0_cExp0_636 : contrib0 (cExp 0) (S6.mk 16 2 1 6 0 3) = [] := by rfl
lemma contrib0_cExp0_637 : contrib0 (cExp 0) (S6.mk 16 2 3 0 2 5) = [] := by rfl
lemma contrib0_cExp0_638 : contrib0 (cExp 0) (S6.mk 16 2 5 0 4 1) = [] := by rfl
lemma contrib0_cExp0_639 : contrib0 (cExp 0) (S6.mk 16 2 7 0 0 3) = [] := by rfl
lemma contrib0_cExp0_640 : contrib0 (cExp 0) (S6.mk 16 3 0 4 3 2) = [] := by rfl
lemma contrib0_cExp0_641 : contrib0 (cExp 0) (S6.mk 16 3 4 4 1 0) = [] := by rfl
lemma contrib0_cExp0_642 : contrib0 (cExp 0) (S6.mk 16 4 1 2 2 3) = [] := by rfl
lemma contrib0_cExp0_643 : contrib0 (cExp 0) (S6.mk 16 4 5 2 0 1) = [] := by rfl
lemma contrib0_cExp0_644 : contrib0 (cExp 0) (S6.mk 16 5 0 0 5 2) = [] := by rfl
lemma contrib0_cExp0_645 : contrib0 (cExp 0) (S6.mk 16 5 2 0 1 4) = [] := by rfl
lemma contrib0_cExp0_646 : contrib0 (cExp 0) (S6.mk 16 5 4 0 3 0) = [] := by rfl
lemma contrib0_cExp0_647 : contrib0 (cExp 0) (S6.mk 16 7 0 2 1 2) = [] := by rfl
lemma contrib0_cExp0_648 : contrib0 (cExp 0) (S6.mk 16 8 1 0 0 3) = [] := by rfl
lemma contrib0_cExp0_649 : contrib0 (cExp 0) (S6.mk 17 0 0 5 0 6) = [] := by rfl
lemma contrib0_cExp0_650 : contrib0 (cExp 0) (S6.mk 17 0 0 5 6 0) = [] := by rfl
lemma contrib0_cExp0_651 : contrib0 (cExp 0) (S6.mk 17 0 0 11 0 0) = [] := by rfl
lemma contrib0_cExp0_652 : contrib0 (cExp 0) (S6.mk 17 0 2 5 2 2) = [] := by rfl
lemma contrib0_cExp0_653 : contrib0 (cExp 0) (S6.mk 17 0 6 5 0 0) = [] := by rfl
lemma contrib0_cExp0_654 : contrib0 (cExp 0) (S6.mk 17 1 1 3 5 1) = [] := by rfl
lemma contrib0_cExp0_655 : contrib0 (cExp 0) (S6.mk 17 1 3 3 1 3) = [] := by rfl
lemma contrib0_cExp0_656 : contrib0 (cExp 0) (S6.mk 17 2 0 1 2 6) = [] := by rfl
lemma contrib0_cExp0_657 : contrib0 (cExp 0) (S6.mk 17 2 0 1 8 0) = [] := by rfl
lemma contrib0_cExp0_658 : contrib0 (cExp 0) (S6.mk 17 2 0 7 2 0) = [] := by rfl
lemma contrib0_cExp0_659 : contrib0 (cExp 0) (S6.mk 17 2 2 1 4 2) = [] := by rfl
lemma contrib0_cExp0_660 : contrib0 (cExp 0) (S6.mk 17 2 4 1 0 4) = [] := by rfl
lemma contrib0_cExp0_661 : contrib0 (cExp 0) (S6.mk 17 2 6 1 2 0) = [(S6.mk 10 2 0 0 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 2 0 0 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp0_662 : contrib0 (cExp 0) (S6.mk 17 3 1 5 1 1) = [] := by rfl
lemma contrib0_cExp0_663 : contrib0 (cExp 0) (S6.mk 17 4 0 3 4 0) = [] := by rfl
lemma contrib0_cExp0_664 : contrib0 (cExp 0) (S6.mk 17 4 2 3 0 2) = [] := by rfl
lemma contrib0_cExp0_665 : contrib0 (cExp 0) (S6.mk 17 5 1 1 3 1) = [] := by rfl
lemma contrib0_cExp0_666 : contrib0 (cExp 0) (S6.mk 17 6 0 5 0 0) = [] := by rfl
lemma contrib0_cExp0_667 : contrib0 (cExp 0) (S6.mk 17 8 0 1 2 0) = [] := by rfl
lemma contrib0_cExp0_668 : contrib0 (cExp 0) (S6.mk 18 0 1 0 4 5) = [] := by rfl
lemma contrib0_cExp0_669 : contrib0 (cExp 0) (S6.mk 18 0 3 0 0 7) = [] := by rfl
lemma contrib0_cExp0_670 : contrib0 (cExp 0) (S6.mk 18 0 3 0 6 1) = [] := by rfl
lemma contrib0_cExp0_671 : contrib0 (cExp 0) (S6.mk 18 0 3 6 0 1) = [] := by rfl
lemma contrib0_cExp0_672 : contrib0 (cExp 0) (S6.mk 18 0 5 0 2 3) = [] := by rfl
lemma contrib0_cExp0_673 : contrib0 (cExp 0) (S6.mk 18 0 9 0 0 1) = [] := by rfl
lemma contrib0_cExp0_674 : contrib0 (cExp 0) (S6.mk 18 1 0 4 1 4) = [] := by rfl
lemma contrib0_cExp0_675 : contrib0 (cExp 0) (S6.mk 18 1 2 4 3 0) = [] := by rfl
lemma contrib0_cExp0_676 : contrib0 (cExp 0) (S6.mk 18 2 1 2 0 5) = [] := by rfl
lemma contrib0_cExp0_677 : contrib0 (cExp 0) (S6.mk 18 2 3 2 2 1) = [] := by rfl
lemma contrib0_cExp0_678 : contrib0 (cExp 0) (S6.mk 18 3 0 0 3 4) = [] := by rfl
lemma contrib0_cExp0_679 : contrib0 (cExp 0) (S6.mk 18 3 2 0 5 0) = [] := by rfl
lemma contrib0_cExp0_680 : contrib0 (cExp 0) (S6.mk 18 3 4 0 1 2) = [] := by rfl
lemma contrib0_cExp0_681 : contrib0 (cExp 0) (S6.mk 18 5 2 2 1 0) = [] := by rfl
lemma contrib0_cExp0_682 : contrib0 (cExp 0) (S6.mk 18 6 3 0 0 1) = [] := by rfl
lemma contrib0_cExp0_683 : contrib0 (cExp 0) (S6.mk 19 0 0 1 0 8) = [] := by rfl
lemma contrib0_cExp0_684 : contrib0 (cExp 0) (S6.mk 19 0 0 1 6 2) = [] := by rfl
lemma contrib0_cExp0_685 : contrib0 (cExp 0) (S6.mk 19 0 0 7 0 2) = [] := by rfl
lemma contrib0_cExp0_686 : contrib0 (cExp 0) (S6.mk 19 0 2 1 2 4) = [] := by rfl
lemma contrib0_cExp0_687 : contrib0 (cExp 0) (S6.mk 19 0 4 1 4 0) = [] := by rfl
lemma contrib0_cExp0_688 : contrib0 (cExp 0) (S6.mk 19 0 6 1 0 2) = [] := by rfl
lemma contrib0_cExp0_689 : contrib0 (cExp 0) (S6.mk 19 2 0 3 2 2) = [] := by rfl
lemma contrib0_cExp0_690 : contrib0 (cExp 0) (S6.mk 19 2 4 3 0 0) = [] := by rfl
lemma contrib0_cExp0_691 : contrib0 (cExp 0) (S6.mk 19 3 1 1 1 3) = [] := by rfl
lemma contrib0_cExp0_692 : contrib0 (cExp 0) (S6.mk 19 6 0 1 0 2) = [] := by rfl
lemma contrib0_cExp0_693 : contrib0 (cExp 0) (S6.mk 20 0 1 2 4 1) = [] := by rfl
lemma contrib0_cExp0_694 : contrib0 (cExp 0) (S6.mk 20 0 3 2 0 3) = [] := by rfl
lemma contrib0_cExp0_695 : contrib0 (cExp 0) (S6.mk 20 1 0 0 1 6) = [] := by rfl
lemma contrib0_cExp0_696 : contrib0 (cExp 0) (S6.mk 20 1 0 0 7 0) = [] := by rfl
lemma contrib0_cExp0_697 : contrib0 (cExp 0) (S6.mk 20 1 0 6 1 0) = [] := by rfl
lemma contrib0_cExp0_698 : contrib0 (cExp 0) (S6.mk 20 1 2 0 3 2) = [] := by rfl
lemma contrib0_cExp0_699 : contrib0 (cExp 0) (S6.mk 20 1 6 0 1 0) = [] := by rfl
lemma contrib0_cExp0_700 : contrib0 (cExp 0) (S6.mk 20 2 1 4 0 1) = [] := by rfl
lemma contrib0_cExp0_701 : contrib0 (cExp 0) (S6.mk 20 3 0 2 3 0) = [] := by rfl
lemma contrib0_cExp0_702 : contrib0 (cExp 0) (S6.mk 20 4 1 0 2 1) = [] := by rfl
lemma contrib0_cExp0_703 : contrib0 (cExp 0) (S6.mk 20 7 0 0 1 0) = [] := by rfl
lemma contrib0_cExp0_704 : contrib0 (cExp 0) (S6.mk 21 0 0 3 0 4) = [] := by rfl
lemma contrib0_cExp0_705 : contrib0 (cExp 0) (S6.mk 21 0 2 3 2 0) = [] := by rfl
lemma contrib0_cExp0_706 : contrib0 (cExp 0) (S6.mk 21 1 3 1 1 1) = [] := by rfl
lemma contrib0_cExp0_707 : contrib0 (cExp 0) (S6.mk 21 4 2 1 0 0) = [] := by rfl
lemma contrib0_cExp0_708 : contrib0 (cExp 0) (S6.mk 22 1 0 2 1 2) = [] := by rfl
lemma contrib0_cExp0_709 : contrib0 (cExp 0) (S6.mk 22 2 1 0 0 3) = [] := by rfl
lemma contrib0_cExp0_710 : contrib0 (cExp 0) (S6.mk 23 0 0 5 0 0) = [] := by rfl
lemma contrib0_cExp0_711 : contrib0 (cExp 0) (S6.mk 23 2 0 1 2 0) = [] := by rfl
lemma contrib0_cExp0_712 : contrib0 (cExp 0) (S6.mk 24 0 3 0 0 1) = [] := by rfl
lemma contrib0_cExp0_713 : contrib0 (cExp 0) (S6.mk 25 0 0 1 0 2) = [] := by rfl
lemma contrib0_cExp0_714 : contrib0 (cExp 0) (S6.mk 26 1 0 0 1 0) = [] := by rfl

lemma contrib0_cExp4_0 : contrib0 (cExp 4) (S6.mk 0 0 9 6 0 13) = [] := by rfl
lemma contrib0_cExp4_1 : contrib0 (cExp 4) (S6.mk 0 0 9 6 6 7) = [] := by rfl
lemma contrib0_cExp4_2 : contrib0 (cExp 4) (S6.mk 0 0 9 6 12 1) = [] := by rfl
lemma contrib0_cExp4_3 : contrib0 (cExp 4) (S6.mk 0 0 9 12 0 7) = [] := by rfl
lemma contrib0_cExp4_4 : contrib0 (cExp 4) (S6.mk 0 0 9 12 6 1) = [] := by rfl
lemma contrib0_cExp4_5 : contrib0 (cExp 4) (S6.mk 0 0 9 18 0 1) = [] := by rfl
lemma contrib0_cExp4_6 : contrib0 (cExp 4) (S6.mk 0 0 11 6 8 3) = [] := by rfl
lemma contrib0_cExp4_7 : contrib0 (cExp 4) (S6.mk 0 0 11 12 2 3) = [] := by rfl
lemma contrib0_cExp4_8 : contrib0 (cExp 4) (S6.mk 0 0 15 6 0 7) = [(S6.mk 0 0 3 4 0 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_9 : contrib0 (cExp 4) (S6.mk 0 0 15 6 6 1) = [(S6.mk 0 0 3 4 6 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_10 : contrib0 (cExp 4) (S6.mk 0 0 17 6 2 3) = [(S6.mk 0 0 5 4 2 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_11 : contrib0 (cExp 4) (S6.mk 0 0 21 6 0 1) = [(S6.mk 0 0 9 4 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_12 : contrib0 (cExp 4) (S6.mk 0 1 12 4 1 10) = [(S6.mk 0 1 0 2 1 9, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_13 : contrib0 (cExp 4) (S6.mk 0 1 14 4 3 6) = [(S6.mk 0 1 2 2 3 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_14 : contrib0 (cExp 4) (S6.mk 0 1 16 4 5 2) = [(S6.mk 0 1 4 2 5 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_15 : contrib0 (cExp 4) (S6.mk 0 1 18 4 1 4) = [(S6.mk 0 1 6 2 1 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_16 : contrib0 (cExp 4) (S6.mk 0 2 11 2 4 9) = [] := by rfl
lemma contrib0_cExp4_17 : contrib0 (cExp 4) (S6.mk 0 2 11 2 10 3) = [] := by rfl
lemma contrib0_cExp4_18 : contrib0 (cExp 4) (S6.mk 0 2 11 8 4 3) = [] := by rfl
lemma contrib0_cExp4_19 : contrib0 (cExp 4) (S6.mk 0 2 13 2 0 11) = [(S6.mk 0 2 1 0 0 10, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_20 : contrib0 (cExp 4) (S6.mk 0 2 15 2 2 7) = [(S6.mk 0 2 3 0 2 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_21 : contrib0 (cExp 4) (S6.mk 0 2 17 2 4 3) = [(S6.mk 0 2 5 0 4 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_22 : contrib0 (cExp 4) (S6.mk 0 2 19 2 0 5) = [(S6.mk 0 2 7 0 0 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_23 : contrib0 (cExp 4) (S6.mk 0 3 10 6 1 8) = [] := by rfl
lemma contrib0_cExp4_24 : contrib0 (cExp 4) (S6.mk 0 3 10 12 1 2) = [] := by rfl
lemma contrib0_cExp4_25 : contrib0 (cExp 4) (S6.mk 0 3 12 6 3 4) = [(S6.mk 0 3 0 4 3 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_26 : contrib0 (cExp 4) (S6.mk 0 3 16 6 1 2) = [(S6.mk 0 3 4 4 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_27 : contrib0 (cExp 4) (S6.mk 0 4 11 4 6 3) = [] := by rfl
lemma contrib0_cExp4_28 : contrib0 (cExp 4) (S6.mk 0 4 13 4 2 5) = [(S6.mk 0 4 1 2 2 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_29 : contrib0 (cExp 4) (S6.mk 0 4 17 4 0 3) = [(S6.mk 0 4 5 2 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_30 : contrib0 (cExp 4) (S6.mk 0 5 10 2 3 8) = [] := by rfl
lemma contrib0_cExp4_31 : contrib0 (cExp 4) (S6.mk 0 5 12 2 5 4) = [(S6.mk 0 5 0 0 5 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_32 : contrib0 (cExp 4) (S6.mk 0 5 14 2 1 6) = [(S6.mk 0 5 2 0 1 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_33 : contrib0 (cExp 4) (S6.mk 0 5 16 2 3 2) = [(S6.mk 0 5 4 0 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_34 : contrib0 (cExp 4) (S6.mk 0 6 9 6 0 7) = [] := by rfl
lemma contrib0_cExp4_35 : contrib0 (cExp 4) (S6.mk 0 6 9 6 6 1) = [] := by rfl
lemma contrib0_cExp4_36 : contrib0 (cExp 4) (S6.mk 0 6 9 12 0 1) = [] := by rfl
lemma contrib0_cExp4_37 : contrib0 (cExp 4) (S6.mk 0 6 11 6 2 3) = [] := by rfl
lemma contrib0_cExp4_38 : contrib0 (cExp 4) (S6.mk 0 7 10 4 5 2) = [] := by rfl
lemma contrib0_cExp4_39 : contrib0 (cExp 4) (S6.mk 0 7 12 4 1 4) = [(S6.mk 0 7 0 2 1 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_40 : contrib0 (cExp 4) (S6.mk 0 8 11 2 4 3) = [] := by rfl
lemma contrib0_cExp4_41 : contrib0 (cExp 4) (S6.mk 0 8 13 2 0 5) = [(S6.mk 0 8 1 0 0 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_42 : contrib0 (cExp 4) (S6.mk 0 12 9 6 0 1) = [] := by rfl
lemma contrib0_cExp4_43 : contrib0 (cExp 4) (S6.mk 1 0 12 7 0 8) = [(S6.mk 1 0 0 5 0 7, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_44 : contrib0 (cExp 4) (S6.mk 1 0 12 7 6 2) = [(S6.mk 1 0 0 5 6 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_45 : contrib0 (cExp 4) (S6.mk 1 0 14 7 2 4) = [(S6.mk 1 0 2 5 2 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_46 : contrib0 (cExp 4) (S6.mk 1 0 18 7 0 2) = [(S6.mk 1 0 6 5 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_47 : contrib0 (cExp 4) (S6.mk 1 1 13 5 5 3) = [(S6.mk 1 1 1 3 5 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_48 : contrib0 (cExp 4) (S6.mk 1 1 15 5 1 5) = [(S6.mk 0 0 9 4 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 3 3 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_49 : contrib0 (cExp 4) (S6.mk 1 2 12 3 2 8) = [(S6.mk 0 1 6 2 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 1 2 7, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_50 : contrib0 (cExp 4) (S6.mk 1 2 12 9 2 2) = [(S6.mk 1 2 0 7 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_51 : contrib0 (cExp 4) (S6.mk 1 2 14 3 4 4) = [(S6.mk 1 2 2 1 4 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_52 : contrib0 (cExp 4) (S6.mk 1 2 18 3 2 2) = [(S6.mk 1 2 6 1 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_53 : contrib0 (cExp 4) (S6.mk 1 3 7 1 7 9) = [(S6.mk 0 2 1 0 6 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_54 : contrib0 (cExp 4) (S6.mk 1 3 7 1 13 3) = [] := by rfl
lemma contrib0_cExp4_55 : contrib0 (cExp 4) (S6.mk 1 3 7 7 7 3) = [] := by rfl
lemma contrib0_cExp4_56 : contrib0 (cExp 4) (S6.mk 1 3 9 1 3 11) = [(S6.mk 0 2 3 0 2 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_57 : contrib0 (cExp 4) (S6.mk 1 3 9 1 9 5) = [(S6.mk 0 2 3 0 8 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_58 : contrib0 (cExp 4) (S6.mk 1 3 9 7 3 5) = [(S6.mk 0 2 3 6 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_59 : contrib0 (cExp 4) (S6.mk 1 3 11 1 5 7) = [(S6.mk 0 2 5 0 4 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_60 : contrib0 (cExp 4) (S6.mk 1 3 11 1 11 1) = [] := by rfl
lemma contrib0_cExp4_61 : contrib0 (cExp 4) (S6.mk 1 3 11 7 5 1) = [] := by rfl
lemma contrib0_cExp4_62 : contrib0 (cExp 4) (S6.mk 1 3 13 1 1 9) = [(S6.mk 0 2 7 0 0 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_63 : contrib0 (cExp 4) (S6.mk 1 3 13 1 7 3) = [] := by rfl
lemma contrib0_cExp4_64 : contrib0 (cExp 4) (S6.mk 1 3 13 7 1 3) = [(S6.mk 1 3 1 5 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_65 : contrib0 (cExp 4) (S6.mk 1 3 15 1 3 5) = [(S6.mk 0 2 9 0 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_66 : contrib0 (cExp 4) (S6.mk 1 3 17 1 5 1) = [] := by rfl
lemma contrib0_cExp4_67 : contrib0 (cExp 4) (S6.mk 1 4 8 5 6 4) = [(S6.mk 0 0 1 4 4 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_68 : contrib0 (cExp 4) (S6.mk 1 4 10 5 2 6) = [(S6.mk 0 0 3 4 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 4 4 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_69 : contrib0 (cExp 4) (S6.mk 1 4 12 5 4 2) = [(S6.mk 0 0 5 4 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 0 3 4 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_70 : contrib0 (cExp 4) (S6.mk 1 5 7 3 3 9) = [(S6.mk 0 1 0 2 1 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 1 2 2 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_71 : contrib0 (cExp 4) (S6.mk 1 5 7 3 9 3) = [(S6.mk 0 1 0 2 7 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_72 : contrib0 (cExp 4) (S6.mk 1 5 7 9 3 3) = [(S6.mk 0 1 0 8 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_73 : contrib0 (cExp 4) (S6.mk 1 5 9 3 5 5) = [(S6.mk 0 1 2 2 3 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 3 2 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_74 : contrib0 (cExp 4) (S6.mk 1 5 11 3 1 7) = [(S6.mk 0 4 5 2 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_75 : contrib0 (cExp 4) (S6.mk 1 5 11 3 7 1) = [(S6.mk 0 1 4 2 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_76 : contrib0 (cExp 4) (S6.mk 1 5 11 9 1 1) = [] := by rfl
lemma contrib0_cExp4_77 : contrib0 (cExp 4) (S6.mk 1 5 13 3 3 3) = [(S6.mk 0 1 6 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 1 1 3 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_78 : contrib0 (cExp 4) (S6.mk 1 5 17 3 1 1) = [(S6.mk 1 5 5 1 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_79 : contrib0 (cExp 4) (S6.mk 1 6 6 1 6 8) = [(S6.mk 0 5 0 0 5 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_80 : contrib0 (cExp 4) (S6.mk 1 6 6 1 12 2) = [] := by rfl
lemma contrib0_cExp4_81 : contrib0 (cExp 4) (S6.mk 1 6 6 7 6 2) = [] := by rfl
lemma contrib0_cExp4_82 : contrib0 (cExp 4) (S6.mk 1 6 8 1 2 10) = [(S6.mk 0 2 1 0 0 10, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 2 0 1 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_83 : contrib0 (cExp 4) (S6.mk 1 6 8 1 8 4) = [(S6.mk 0 2 1 0 6 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_84 : contrib0 (cExp 4) (S6.mk 1 6 8 7 2 4) = [(S6.mk 0 2 1 6 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_85 : contrib0 (cExp 4) (S6.mk 1 6 10 1 4 6) = [(S6.mk 0 2 3 0 2 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 4 0 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_86 : contrib0 (cExp 4) (S6.mk 1 6 10 1 10 0) = [(S6.mk 0 2 3 0 8 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_87 : contrib0 (cExp 4) (S6.mk 1 6 10 7 4 0) = [(S6.mk 0 2 3 6 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_88 : contrib0 (cExp 4) (S6.mk 1 6 12 1 6 2) = [(S6.mk 0 2 5 0 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_89 : contrib0 (cExp 4) (S6.mk 1 6 14 1 2 4) = [(S6.mk 0 2 7 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_90 : contrib0 (cExp 4) (S6.mk 1 7 7 5 5 3) = [(S6.mk 0 3 0 4 3 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_91 : contrib0 (cExp 4) (S6.mk 1 7 9 5 1 5) = [(S6.mk 0 6 3 4 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_92 : contrib0 (cExp 4) (S6.mk 1 7 11 5 3 1) = [(S6.mk 0 3 4 4 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_93 : contrib0 (cExp 4) (S6.mk 1 8 6 3 2 8) = [(S6.mk 0 7 0 2 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_94 : contrib0 (cExp 4) (S6.mk 1 8 6 3 8 2) = [] := by rfl
lemma contrib0_cExp4_95 : contrib0 (cExp 4) (S6.mk 1 8 6 9 2 2) = [] := by rfl
lemma contrib0_cExp4_96 : contrib0 (cExp 4) (S6.mk 1 8 8 3 4 4) = [(S6.mk 0 4 1 2 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_97 : contrib0 (cExp 4) (S6.mk 1 8 10 3 6 0) = [(S6.mk 0 4 3 2 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_98 : contrib0 (cExp 4) (S6.mk 1 8 12 3 2 2) = [(S6.mk 0 4 5 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 8 0 1 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_99 : contrib0 (cExp 4) (S6.mk 1 9 7 1 1 9) = [(S6.mk 0 8 1 0 0 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_100 : contrib0 (cExp 4) (S6.mk 1 9 9 1 3 5) = [(S6.mk 0 5 2 0 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 8 3 0 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_101 : contrib0 (cExp 4) (S6.mk 1 9 11 1 5 1) = [(S6.mk 0 5 4 0 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_102 : contrib0 (cExp 4) (S6.mk 1 9 13 1 1 3) = [] := by rfl
lemma contrib0_cExp4_103 : contrib0 (cExp 4) (S6.mk 1 10 6 5 4 2) = [] := by rfl
lemma contrib0_cExp4_104 : contrib0 (cExp 4) (S6.mk 1 10 10 5 2 0) = [(S6.mk 0 6 3 4 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_105 : contrib0 (cExp 4) (S6.mk 1 11 7 3 3 3) = [(S6.mk 0 7 0 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_106 : contrib0 (cExp 4) (S6.mk 1 11 11 3 1 1) = [] := by rfl
lemma contrib0_cExp4_107 : contrib0 (cExp 4) (S6.mk 1 12 8 1 2 4) = [(S6.mk 0 8 1 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_108 : contrib0 (cExp 4) (S6.mk 1 14 6 3 2 2) = [] := by rfl
lemma contrib0_cExp4_109 : contrib0 (cExp 4) (S6.mk 2 0 9 2 6 9) = [] := by rfl
lemma contrib0_cExp4_110 : contrib0 (cExp 4) (S6.mk 2 0 9 8 6 3) = [] := by rfl
lemma contrib0_cExp4_111 : contrib0 (cExp 4) (S6.mk 2 0 11 2 2 11) = [] := by rfl
lemma contrib0_cExp4_112 : contrib0 (cExp 4) (S6.mk 2 0 11 8 2 5) = [] := by rfl
lemma contrib0_cExp4_113 : contrib0 (cExp 4) (S6.mk 2 0 13 2 4 7) = [(S6.mk 2 0 1 0 4 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_114 : contrib0 (cExp 4) (S6.mk 2 0 13 2 10 1) = [(S6.mk 2 0 1 0 10 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_115 : contrib0 (cExp 4) (S6.mk 2 0 15 2 6 3) = [(S6.mk 2 0 3 0 6 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_116 : contrib0 (cExp 4) (S6.mk 2 0 17 2 2 5) = [(S6.mk 2 0 5 0 2 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_117 : contrib0 (cExp 4) (S6.mk 2 1 12 6 1 6) = [(S6.mk 0 0 3 4 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 6 5 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 3 4 0 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 0 4 1 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_118 : contrib0 (cExp 4) (S6.mk 2 1 14 6 3 2) = [(S6.mk 0 0 5 4 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 5 4 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 2 4 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_119 : contrib0 (cExp 4) (S6.mk 2 2 9 4 2 9) = [(S6.mk 0 1 0 2 1 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 3 3 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 2 1 9, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_120 : contrib0 (cExp 4) (S6.mk 2 2 9 4 8 3) = [(S6.mk 0 1 0 2 7 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 2 7 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_121 : contrib0 (cExp 4) (S6.mk 2 2 9 10 2 3) = [(S6.mk 0 1 0 8 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 8 1 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_122 : contrib0 (cExp 4) (S6.mk 2 2 11 4 4 5) = [(S6.mk 0 1 2 2 3 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 5 3 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 2 2 3 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_123 : contrib0 (cExp 4) (S6.mk 2 2 13 4 6 1) = [(S6.mk 0 1 4 2 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 4 2 5 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 2 1 2 6 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_124 : contrib0 (cExp 4) (S6.mk 2 2 15 4 2 3) = [(S6.mk 0 1 6 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 6 2 1 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 2 3 2 2 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_125 : contrib0 (cExp 4) (S6.mk 2 3 8 2 5 8) = [(S6.mk 1 2 2 1 4 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_126 : contrib0 (cExp 4) (S6.mk 2 3 8 2 11 2) = [] := by rfl
lemma contrib0_cExp4_127 : contrib0 (cExp 4) (S6.mk 2 3 8 8 5 2) = [] := by rfl
lemma contrib0_cExp4_128 : contrib0 (cExp 4) (S6.mk 2 3 10 2 1 10) = [(S6.mk 0 2 1 0 0 10, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 4 1 0 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 0 0 10, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_129 : contrib0 (cExp 4) (S6.mk 2 3 10 2 7 4) = [(S6.mk 0 2 1 0 6 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 0 6 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_130 : contrib0 (cExp 4) (S6.mk 2 3 12 2 3 6) = [(S6.mk 0 2 3 0 2 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 6 1 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 0 2 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 0 0 3 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_131 : contrib0 (cExp 4) (S6.mk 2 3 14 2 5 2) = [(S6.mk 0 2 5 0 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 5 0 4 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 2 0 5 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_132 : contrib0 (cExp 4) (S6.mk 2 3 16 2 1 4) = [(S6.mk 0 2 7 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 7 0 0 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 4 0 1 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_133 : contrib0 (cExp 4) (S6.mk 2 4 7 6 2 7) = [(S6.mk 1 0 0 5 0 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 1 5 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_134 : contrib0 (cExp 4) (S6.mk 2 4 7 6 8 1) = [(S6.mk 1 0 0 5 6 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_135 : contrib0 (cExp 4) (S6.mk 2 4 9 6 4 3) = [(S6.mk 0 3 0 4 3 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 2 5 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 0 4 3 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_136 : contrib0 (cExp 4) (S6.mk 2 4 13 6 2 1) = [(S6.mk 0 3 4 4 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 6 5 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 4 4 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 4 1 4 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_137 : contrib0 (cExp 4) (S6.mk 2 5 8 4 7 2) = [(S6.mk 1 1 1 3 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_138 : contrib0 (cExp 4) (S6.mk 2 5 14 4 1 2) = [(S6.mk 0 4 5 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 5 2 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 5 2 2 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_139 : contrib0 (cExp 4) (S6.mk 2 6 7 2 10 1) = [(S6.mk 1 2 0 1 8 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_140 : contrib0 (cExp 4) (S6.mk 2 6 7 8 4 1) = [(S6.mk 1 2 0 7 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_141 : contrib0 (cExp 4) (S6.mk 2 6 9 2 6 3) = [(S6.mk 0 5 0 0 5 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 2 1 4 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 0 5 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_142 : contrib0 (cExp 4) (S6.mk 2 6 11 2 2 5) = [(S6.mk 0 5 2 0 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 4 1 0 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 5 1 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 2 0 1 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_143 : contrib0 (cExp 4) (S6.mk 2 6 13 2 4 1) = [(S6.mk 0 5 4 0 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 6 1 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 4 0 3 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 6 1 0 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_144 : contrib0 (cExp 4) (S6.mk 2 7 6 6 1 6) = [(S6.mk 1 6 0 5 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_145 : contrib0 (cExp 4) (S6.mk 2 7 6 6 7 0) = [] := by rfl
lemma contrib0_cExp4_146 : contrib0 (cExp 4) (S6.mk 2 7 6 12 1 0) = [] := by rfl
lemma contrib0_cExp4_147 : contrib0 (cExp 4) (S6.mk 2 7 8 6 3 2) = [(S6.mk 1 3 1 5 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_148 : contrib0 (cExp 4) (S6.mk 2 9 6 2 3 6) = [(S6.mk 1 8 0 1 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_149 : contrib0 (cExp 4) (S6.mk 2 9 6 2 9 0) = [] := by rfl
lemma contrib0_cExp4_150 : contrib0 (cExp 4) (S6.mk 2 9 6 8 3 0) = [] := by rfl
lemma contrib0_cExp4_151 : contrib0 (cExp 4) (S6.mk 2 9 8 2 5 2) = [(S6.mk 1 5 1 1 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_152 : contrib0 (cExp 4) (S6.mk 2 9 12 2 3 0) = [(S6.mk 0 8 3 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 5 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 8 3 0 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_153 : contrib0 (cExp 4) (S6.mk 2 10 7 6 2 1) = [(S6.mk 1 6 0 5 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_154 : contrib0 (cExp 4) (S6.mk 2 11 6 4 5 0) = [] := by rfl
lemma contrib0_cExp4_155 : contrib0 (cExp 4) (S6.mk 2 11 8 4 1 2) = [] := by rfl
lemma contrib0_cExp4_156 : contrib0 (cExp 4) (S6.mk 2 12 7 2 4 1) = [(S6.mk 1 8 0 1 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_157 : contrib0 (cExp 4) (S6.mk 2 15 6 2 3 0) = [] := by rfl
lemma contrib0_cExp4_158 : contrib0 (cExp 4) (S6.mk 3 0 12 3 6 4) = [(S6.mk 3 0 0 1 6 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_159 : contrib0 (cExp 4) (S6.mk 3 1 9 1 1 13) = [(S6.mk 2 0 3 0 0 8, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_160 : contrib0 (cExp 4) (S6.mk 3 1 9 1 7 7) = [(S6.mk 2 0 3 0 6 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_161 : contrib0 (cExp 4) (S6.mk 3 1 9 1 13 1) = [] := by rfl
lemma contrib0_cExp4_162 : contrib0 (cExp 4) (S6.mk 3 1 9 7 1 7) = [(S6.mk 1 0 0 5 0 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 3 6 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 5 0 7, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_163 : contrib0 (cExp 4) (S6.mk 3 1 9 7 7 1) = [(S6.mk 1 0 0 5 6 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 5 6 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_164 : contrib0 (cExp 4) (S6.mk 3 1 9 13 1 1) = [(S6.mk 1 0 0 11 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 11 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_165 : contrib0 (cExp 4) (S6.mk 3 1 15 1 7 1) = [] := by rfl
lemma contrib0_cExp4_166 : contrib0 (cExp 4) (S6.mk 3 3 11 3 5 3) = [(S6.mk 1 2 2 1 4 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 2 1 4 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_167 : contrib0 (cExp 4) (S6.mk 3 3 15 3 3 1) = [(S6.mk 1 2 6 1 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 6 1 2 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 3 3 1 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_168 : contrib0 (cExp 4) (S6.mk 4 0 9 4 6 5) = [(S6.mk 0 0 3 4 6 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_169 : contrib0 (cExp 4) (S6.mk 4 0 11 4 2 7) = [(S6.mk 0 0 5 4 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_170 : contrib0 (cExp 4) (S6.mk 4 0 11 4 8 1) = [] := by rfl
lemma contrib0_cExp4_171 : contrib0 (cExp 4) (S6.mk 4 0 11 10 2 1) = [] := by rfl
lemma contrib0_cExp4_172 : contrib0 (cExp 4) (S6.mk 4 0 17 4 2 1) = [(S6.mk 4 0 5 2 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_173 : contrib0 (cExp 4) (S6.mk 4 1 6 2 7 8) = [(S6.mk 0 1 0 2 7 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 6 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_174 : contrib0 (cExp 4) (S6.mk 4 1 6 2 13 2) = [] := by rfl
lemma contrib0_cExp4_175 : contrib0 (cExp 4) (S6.mk 4 1 6 8 7 2) = [] := by rfl
lemma contrib0_cExp4_176 : contrib0 (cExp 4) (S6.mk 4 1 8 2 3 10) = [(S6.mk 0 1 2 2 3 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 1 2 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_177 : contrib0 (cExp 4) (S6.mk 4 1 8 2 9 4) = [] := by rfl
lemma contrib0_cExp4_178 : contrib0 (cExp 4) (S6.mk 4 1 8 8 3 4) = [] := by rfl
lemma contrib0_cExp4_179 : contrib0 (cExp 4) (S6.mk 4 1 10 2 5 6) = [(S6.mk 2 0 1 0 4 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 4 2 5 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 1 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 1 0 4 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_180 : contrib0 (cExp 4) (S6.mk 4 1 10 2 11 0) = [(S6.mk 2 0 1 0 10 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 1 0 10 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_181 : contrib0 (cExp 4) (S6.mk 4 1 10 8 5 0) = [(S6.mk 2 0 1 6 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 1 6 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_182 : contrib0 (cExp 4) (S6.mk 4 1 12 2 7 2) = [(S6.mk 2 0 3 0 6 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 3 0 6 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 0 7 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_183 : contrib0 (cExp 4) (S6.mk 4 1 14 2 3 4) = [(S6.mk 2 0 5 0 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 5 0 2 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 2 0 3 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_184 : contrib0 (cExp 4) (S6.mk 4 1 16 2 5 0) = [(S6.mk 2 0 7 0 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 7 0 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_185 : contrib0 (cExp 4) (S6.mk 4 1 18 2 1 2) = [(S6.mk 2 0 9 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 9 0 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 6 0 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_186 : contrib0 (cExp 4) (S6.mk 4 2 7 0 6 9) = [(S6.mk 0 2 1 0 6 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_187 : contrib0 (cExp 4) (S6.mk 4 2 7 0 12 3) = [] := by rfl
lemma contrib0_cExp4_188 : contrib0 (cExp 4) (S6.mk 4 2 7 6 6 3) = [] := by rfl
lemma contrib0_cExp4_189 : contrib0 (cExp 4) (S6.mk 4 2 9 0 2 11) = [(S6.mk 0 2 3 0 2 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_190 : contrib0 (cExp 4) (S6.mk 4 2 9 0 8 5) = [(S6.mk 0 2 3 0 8 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_191 : contrib0 (cExp 4) (S6.mk 4 2 9 6 2 5) = [(S6.mk 2 1 0 4 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 6 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 3 5 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 1 0 4 1 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_192 : contrib0 (cExp 4) (S6.mk 4 2 11 0 4 7) = [(S6.mk 0 2 5 0 4 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_193 : contrib0 (cExp 4) (S6.mk 4 2 11 0 10 1) = [] := by rfl
lemma contrib0_cExp4_194 : contrib0 (cExp 4) (S6.mk 4 2 11 6 4 1) = [(S6.mk 2 1 2 4 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 1 2 4 3 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_195 : contrib0 (cExp 4) (S6.mk 4 2 13 0 6 3) = [] := by rfl
lemma contrib0_cExp4_196 : contrib0 (cExp 4) (S6.mk 4 2 15 0 2 5) = [(S6.mk 0 2 9 0 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_197 : contrib0 (cExp 4) (S6.mk 4 2 17 0 4 1) = [] := by rfl
lemma contrib0_cExp4_198 : contrib0 (cExp 4) (S6.mk 4 3 6 4 3 8) = [(S6.mk 0 3 0 4 3 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 0 3 2 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_199 : contrib0 (cExp 4) (S6.mk 4 3 6 4 9 2) = [] := by rfl
lemma contrib0_cExp4_200 : contrib0 (cExp 4) (S6.mk 4 3 6 10 3 2) = [] := by rfl
lemma contrib0_cExp4_201 : contrib0 (cExp 4) (S6.mk 4 3 8 4 5 4) = [(S6.mk 0 0 1 4 4 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_202 : contrib0 (cExp 4) (S6.mk 4 3 10 4 7 0) = [(S6.mk 2 2 1 2 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 3 4 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 2 1 2 6 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_203 : contrib0 (cExp 4) (S6.mk 4 3 12 4 3 2) = [(S6.mk 2 2 3 2 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 5 4 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 2 3 2 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 3 0 2 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_204 : contrib0 (cExp 4) (S6.mk 4 4 7 2 2 9) = [(S6.mk 0 1 0 2 1 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 0 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 1 2 2 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 1 1 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_205 : contrib0 (cExp 4) (S6.mk 4 4 7 2 8 3) = [(S6.mk 0 1 0 2 7 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 6 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_206 : contrib0 (cExp 4) (S6.mk 4 4 7 8 2 3) = [(S6.mk 0 1 0 8 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 7 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_207 : contrib0 (cExp 4) (S6.mk 4 4 9 2 4 5) = [(S6.mk 2 3 0 0 3 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 2 2 3 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 1 2 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 3 2 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 3 1 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 0 0 3 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_208 : contrib0 (cExp 4) (S6.mk 4 4 11 2 6 1) = [(S6.mk 2 3 2 0 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 4 2 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 1 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 2 0 5 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_209 : contrib0 (cExp 4) (S6.mk 4 4 13 2 2 3) = [(S6.mk 2 3 4 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 6 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 6 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 4 0 1 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 4 1 0 2 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_210 : contrib0 (cExp 4) (S6.mk 4 5 6 0 5 8) = [(S6.mk 0 5 0 0 5 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_211 : contrib0 (cExp 4) (S6.mk 4 5 6 0 11 2) = [] := by rfl
lemma contrib0_cExp4_212 : contrib0 (cExp 4) (S6.mk 4 5 6 6 5 2) = [] := by rfl
lemma contrib0_cExp4_213 : contrib0 (cExp 4) (S6.mk 4 5 8 0 1 10) = [(S6.mk 0 2 1 0 0 10, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 5 2 0 1 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_214 : contrib0 (cExp 4) (S6.mk 4 5 8 0 7 4) = [(S6.mk 0 2 1 0 6 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_215 : contrib0 (cExp 4) (S6.mk 4 5 8 6 1 4) = [(S6.mk 0 2 1 6 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_216 : contrib0 (cExp 4) (S6.mk 4 5 10 0 3 6) = [(S6.mk 0 2 3 0 2 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 5 4 0 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_217 : contrib0 (cExp 4) (S6.mk 4 5 10 0 9 0) = [(S6.mk 0 2 3 0 8 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_218 : contrib0 (cExp 4) (S6.mk 4 5 10 6 3 0) = [(S6.mk 2 4 1 4 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 6 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 3 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 4 1 4 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_219 : contrib0 (cExp 4) (S6.mk 4 5 12 0 5 2) = [(S6.mk 0 2 5 0 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_220 : contrib0 (cExp 4) (S6.mk 4 5 14 0 1 4) = [(S6.mk 0 2 7 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_221 : contrib0 (cExp 4) (S6.mk 4 5 16 0 3 0) = [(S6.mk 0 2 9 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_222 : contrib0 (cExp 4) (S6.mk 4 6 7 4 4 3) = [(S6.mk 0 3 0 4 3 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 0 3 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_223 : contrib0 (cExp 4) (S6.mk 4 6 9 4 0 5) = [(S6.mk 0 6 3 4 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_224 : contrib0 (cExp 4) (S6.mk 4 6 11 4 2 1) = [(S6.mk 2 5 2 2 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 4 4 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 4 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 5 2 2 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_225 : contrib0 (cExp 4) (S6.mk 4 7 6 2 1 8) = [(S6.mk 0 7 0 2 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 6 0 1 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_226 : contrib0 (cExp 4) (S6.mk 4 7 6 2 7 2) = [] := by rfl
lemma contrib0_cExp4_227 : contrib0 (cExp 4) (S6.mk 4 7 6 8 1 2) = [] := by rfl
lemma contrib0_cExp4_228 : contrib0 (cExp 4) (S6.mk 4 7 8 2 3 4) = [(S6.mk 0 4 1 2 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 1 1 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_229 : contrib0 (cExp 4) (S6.mk 4 7 10 2 5 0) = [(S6.mk 2 6 1 0 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 3 2 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 3 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 6 1 0 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_230 : contrib0 (cExp 4) (S6.mk 4 7 12 2 1 2) = [(S6.mk 2 6 3 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 5 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 6 3 0 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 7 0 0 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_231 : contrib0 (cExp 4) (S6.mk 4 8 7 0 6 3) = [(S6.mk 0 5 0 0 5 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_232 : contrib0 (cExp 4) (S6.mk 4 8 7 6 0 3) = [] := by rfl
lemma contrib0_cExp4_233 : contrib0 (cExp 4) (S6.mk 4 8 9 0 2 5) = [(S6.mk 0 5 2 0 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 8 3 0 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_234 : contrib0 (cExp 4) (S6.mk 4 8 11 0 4 1) = [(S6.mk 0 5 4 0 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_235 : contrib0 (cExp 4) (S6.mk 4 8 13 0 0 3) = [] := by rfl
lemma contrib0_cExp4_236 : contrib0 (cExp 4) (S6.mk 4 9 6 4 3 2) = [] := by rfl
lemma contrib0_cExp4_237 : contrib0 (cExp 4) (S6.mk 4 9 10 4 1 0) = [(S6.mk 2 8 1 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 6 3 4 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 8 1 2 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_238 : contrib0 (cExp 4) (S6.mk 4 10 7 2 2 3) = [(S6.mk 0 7 0 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 6 0 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_239 : contrib0 (cExp 4) (S6.mk 4 10 11 2 0 1) = [] := by rfl
lemma contrib0_cExp4_240 : contrib0 (cExp 4) (S6.mk 4 11 6 0 5 2) = [] := by rfl
lemma contrib0_cExp4_241 : contrib0 (cExp 4) (S6.mk 4 11 8 0 1 4) = [(S6.mk 0 8 1 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_242 : contrib0 (cExp 4) (S6.mk 4 11 10 0 3 0) = [(S6.mk 0 8 3 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_243 : contrib0 (cExp 4) (S6.mk 4 13 6 2 1 2) = [] := by rfl
lemma contrib0_cExp4_244 : contrib0 (cExp 4) (S6.mk 4 14 7 0 0 3) = [] := by rfl
lemma contrib0_cExp4_245 : contrib0 (cExp 4) (S6.mk 5 0 10 5 4 4) = [(S6.mk 0 0 1 4 4 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 1 4 4 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_246 : contrib0 (cExp 4) (S6.mk 5 0 12 5 0 6) = [(S6.mk 0 0 3 4 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 6 5 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 3 4 0 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 0 0 3 0 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_247 : contrib0 (cExp 4) (S6.mk 5 0 14 5 2 2) = [(S6.mk 0 0 5 4 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 5 4 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 0 2 3 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_248 : contrib0 (cExp 4) (S6.mk 5 1 7 3 5 7) = [(S6.mk 1 1 1 3 5 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 1 2 4 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_249 : contrib0 (cExp 4) (S6.mk 5 1 7 3 11 1) = [] := by rfl
lemma contrib0_cExp4_250 : contrib0 (cExp 4) (S6.mk 5 1 7 9 5 1) = [] := by rfl
lemma contrib0_cExp4_251 : contrib0 (cExp 4) (S6.mk 5 1 9 3 1 9) = [(S6.mk 0 1 0 2 1 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 0 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 3 3 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 3 2 0 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 2 1 9, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 1 0 9, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_252 : contrib0 (cExp 4) (S6.mk 5 1 9 3 7 3) = [(S6.mk 0 1 0 2 7 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 6 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 2 7 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 1 6 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_253 : contrib0 (cExp 4) (S6.mk 5 1 9 9 1 3) = [(S6.mk 0 1 0 8 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 7 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 8 1 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 7 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_254 : contrib0 (cExp 4) (S6.mk 5 1 11 3 3 5) = [(S6.mk 0 1 2 2 3 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 1 2 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 5 3 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 5 2 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 2 2 3 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 2 1 2 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_255 : contrib0 (cExp 4) (S6.mk 5 1 13 3 5 1) = [(S6.mk 0 1 4 2 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 1 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 4 2 5 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 4 1 4 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 1 1 1 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_256 : contrib0 (cExp 4) (S6.mk 5 1 15 3 1 3) = [(S6.mk 0 1 6 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 6 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 6 2 1 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 6 1 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 1 3 1 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_257 : contrib0 (cExp 4) (S6.mk 5 2 6 7 2 6) = [(S6.mk 1 2 0 7 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 6 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_258 : contrib0 (cExp 4) (S6.mk 5 2 6 13 2 0) = [] := by rfl
lemma contrib0_cExp4_259 : contrib0 (cExp 4) (S6.mk 5 2 8 1 4 8) = [(S6.mk 1 2 2 1 4 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 2 0 3 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_260 : contrib0 (cExp 4) (S6.mk 5 2 8 1 10 2) = [] := by rfl
lemma contrib0_cExp4_261 : contrib0 (cExp 4) (S6.mk 5 2 8 7 4 2) = [] := by rfl
lemma contrib0_cExp4_262 : contrib0 (cExp 4) (S6.mk 5 2 10 1 0 10) = [(S6.mk 0 2 1 0 0 10, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 2 4 1 0 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 1 0 0 10, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_263 : contrib0 (cExp 4) (S6.mk 5 2 10 1 6 4) = [(S6.mk 0 2 1 0 6 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 1 0 6 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_264 : contrib0 (cExp 4) (S6.mk 5 2 10 7 0 4) = [(S6.mk 0 2 1 6 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 1 6 0 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_265 : contrib0 (cExp 4) (S6.mk 5 2 12 1 2 6) = [(S6.mk 0 2 3 0 2 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 2 6 1 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 6 0 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 0 2 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_266 : contrib0 (cExp 4) (S6.mk 5 2 12 7 2 0) = [(S6.mk 0 2 3 6 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 3 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 6 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 3 5 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_267 : contrib0 (cExp 4) (S6.mk 5 2 14 1 4 2) = [(S6.mk 0 2 5 0 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 5 0 4 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_268 : contrib0 (cExp 4) (S6.mk 5 2 16 1 0 4) = [(S6.mk 0 2 7 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 7 0 0 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_269 : contrib0 (cExp 4) (S6.mk 5 3 7 5 1 7) = [(S6.mk 1 0 0 5 0 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 3 1 5 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 1 4 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_270 : contrib0 (cExp 4) (S6.mk 5 3 7 5 7 1) = [(S6.mk 1 0 0 5 6 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_271 : contrib0 (cExp 4) (S6.mk 5 3 7 11 1 1) = [(S6.mk 1 0 0 11 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_272 : contrib0 (cExp 4) (S6.mk 5 3 9 5 3 3) = [(S6.mk 0 3 0 4 3 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 0 3 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 2 5 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 0 4 3 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 2 0 3 2 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_273 : contrib0 (cExp 4) (S6.mk 5 3 13 5 1 1) = [(S6.mk 0 3 4 4 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 4 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 6 5 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 4 4 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 2 4 3 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 3 1 3 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_274 : contrib0 (cExp 4) (S6.mk 5 4 6 3 4 6) = [(S6.mk 1 4 0 3 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 0 2 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_275 : contrib0 (cExp 4) (S6.mk 5 4 6 3 10 0) = [] := by rfl
lemma contrib0_cExp4_276 : contrib0 (cExp 4) (S6.mk 5 4 6 9 4 0) = [] := by rfl
lemma contrib0_cExp4_277 : contrib0 (cExp 4) (S6.mk 5 4 8 3 6 2) = [(S6.mk 1 1 1 3 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 1 2 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_278 : contrib0 (cExp 4) (S6.mk 5 4 10 3 2 4) = [(S6.mk 0 4 1 2 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 1 1 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 3 3 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 3 2 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 1 2 2 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 3 1 1 1 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_279 : contrib0 (cExp 4) (S6.mk 5 4 12 3 4 0) = [(S6.mk 0 4 3 2 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 3 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 5 3 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 5 2 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 3 2 4 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 3 3 1 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_280 : contrib0 (cExp 4) (S6.mk 5 4 14 3 0 2) = [(S6.mk 0 4 5 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 4 5 2 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 4 2 1 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_281 : contrib0 (cExp 4) (S6.mk 5 5 7 1 3 7) = [(S6.mk 1 2 0 1 2 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 0 1 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 1 1 3 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 4 1 0 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_282 : contrib0 (cExp 4) (S6.mk 5 5 7 1 9 1) = [(S6.mk 1 2 0 1 8 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 0 7 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_283 : contrib0 (cExp 4) (S6.mk 5 5 7 7 3 1) = [(S6.mk 1 2 0 7 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 6 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_284 : contrib0 (cExp 4) (S6.mk 5 5 9 1 5 3) = [(S6.mk 0 5 0 0 5 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 2 2 1 4 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 2 0 3 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 0 5 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_285 : contrib0 (cExp 4) (S6.mk 5 5 11 1 1 5) = [(S6.mk 0 5 2 0 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 2 4 1 0 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 5 5 1 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 4 5 0 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 2 0 1 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_286 : contrib0 (cExp 4) (S6.mk 5 5 13 1 3 1) = [(S6.mk 0 5 4 0 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 2 6 1 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 6 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 4 0 3 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_287 : contrib0 (cExp 4) (S6.mk 5 6 6 5 0 6) = [(S6.mk 1 6 0 5 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_288 : contrib0 (cExp 4) (S6.mk 5 6 6 5 6 0) = [] := by rfl
lemma contrib0_cExp4_289 : contrib0 (cExp 4) (S6.mk 5 6 8 5 2 2) = [(S6.mk 1 3 1 5 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 1 4 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_290 : contrib0 (cExp 4) (S6.mk 5 6 12 5 0 0) = [(S6.mk 0 6 3 4 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 6 3 4 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_291 : contrib0 (cExp 4) (S6.mk 5 7 7 3 5 1) = [(S6.mk 1 4 0 3 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 0 2 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_292 : contrib0 (cExp 4) (S6.mk 5 7 9 3 1 3) = [(S6.mk 0 7 0 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 6 0 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 2 3 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 7 0 2 1 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 6 0 1 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_293 : contrib0 (cExp 4) (S6.mk 5 8 6 1 2 6) = [(S6.mk 1 8 0 1 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 7 0 0 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_294 : contrib0 (cExp 4) (S6.mk 5 8 6 1 8 0) = [] := by rfl
lemma contrib0_cExp4_295 : contrib0 (cExp 4) (S6.mk 5 8 6 7 2 0) = [] := by rfl
lemma contrib0_cExp4_296 : contrib0 (cExp 4) (S6.mk 5 8 8 1 4 2) = [(S6.mk 1 5 1 1 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 4 1 0 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_297 : contrib0 (cExp 4) (S6.mk 5 8 12 1 2 0) = [(S6.mk 0 8 3 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 5 5 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 4 5 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 8 3 0 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_298 : contrib0 (cExp 4) (S6.mk 5 9 7 5 1 1) = [(S6.mk 1 6 0 5 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_299 : contrib0 (cExp 4) (S6.mk 5 10 6 3 4 0) = [] := by rfl
lemma contrib0_cExp4_300 : contrib0 (cExp 4) (S6.mk 5 10 8 3 0 2) = [] := by rfl
lemma contrib0_cExp4_301 : contrib0 (cExp 4) (S6.mk 5 11 7 1 3 1) = [(S6.mk 1 8 0 1 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 7 0 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_302 : contrib0 (cExp 4) (S6.mk 5 14 6 1 2 0) = [] := by rfl
lemma contrib0_cExp4_303 : contrib0 (cExp 4) (S6.mk 6 0 7 0 4 11) = [(S6.mk 2 0 1 0 4 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_304 : contrib0 (cExp 4) (S6.mk 6 0 7 0 10 5) = [(S6.mk 2 0 1 0 10 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_305 : contrib0 (cExp 4) (S6.mk 6 0 7 6 4 5) = [(S6.mk 2 0 1 6 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_306 : contrib0 (cExp 4) (S6.mk 6 0 9 0 0 13) = [(S6.mk 2 0 3 0 0 8, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_307 : contrib0 (cExp 4) (S6.mk 6 0 9 0 6 7) = [(S6.mk 2 0 3 0 6 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_308 : contrib0 (cExp 4) (S6.mk 6 0 9 0 12 1) = [] := by rfl
lemma contrib0_cExp4_309 : contrib0 (cExp 4) (S6.mk 6 0 9 6 0 7) = [(S6.mk 1 0 0 5 0 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 3 6 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 0 5 0 7, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_310 : contrib0 (cExp 4) (S6.mk 6 0 9 6 6 1) = [(S6.mk 1 0 0 5 6 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 0 5 6 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_311 : contrib0 (cExp 4) (S6.mk 6 0 9 12 0 1) = [(S6.mk 1 0 0 11 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 0 11 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_312 : contrib0 (cExp 4) (S6.mk 6 0 11 0 2 9) = [(S6.mk 2 0 5 0 2 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_313 : contrib0 (cExp 4) (S6.mk 6 0 11 0 8 3) = [] := by rfl
lemma contrib0_cExp4_314 : contrib0 (cExp 4) (S6.mk 6 0 11 6 2 3) = [(S6.mk 1 0 2 5 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 2 5 2 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_315 : contrib0 (cExp 4) (S6.mk 6 0 13 0 4 5) = [(S6.mk 2 0 7 0 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_316 : contrib0 (cExp 4) (S6.mk 6 0 15 0 0 7) = [(S6.mk 2 0 9 0 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_317 : contrib0 (cExp 4) (S6.mk 6 0 15 0 6 1) = [] := by rfl
lemma contrib0_cExp4_318 : contrib0 (cExp 4) (S6.mk 6 0 15 6 0 1) = [(S6.mk 1 0 6 5 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 6 5 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 6 0 3 4 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_319 : contrib0 (cExp 4) (S6.mk 6 0 17 0 2 3) = [] := by rfl
lemma contrib0_cExp4_320 : contrib0 (cExp 4) (S6.mk 6 0 21 0 0 1) = [] := by rfl
lemma contrib0_cExp4_321 : contrib0 (cExp 4) (S6.mk 6 1 6 4 7 4) = [] := by rfl
lemma contrib0_cExp4_322 : contrib0 (cExp 4) (S6.mk 6 1 8 4 3 6) = [(S6.mk 2 1 2 4 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 2 3 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_323 : contrib0 (cExp 4) (S6.mk 6 1 8 4 9 0) = [] := by rfl
lemma contrib0_cExp4_324 : contrib0 (cExp 4) (S6.mk 6 1 8 10 3 0) = [] := by rfl
lemma contrib0_cExp4_325 : contrib0 (cExp 4) (S6.mk 6 1 10 4 5 2) = [(S6.mk 1 1 1 3 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 1 2 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 1 3 5 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 0 1 2 4 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_326 : contrib0 (cExp 4) (S6.mk 6 1 12 4 1 4) = [(S6.mk 1 1 3 3 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 3 2 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 3 3 1 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 0 3 2 0 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 6 1 0 2 1 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_327 : contrib0 (cExp 4) (S6.mk 6 1 14 4 3 0) = [(S6.mk 1 1 5 3 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 5 2 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 5 3 3 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 0 5 2 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_328 : contrib0 (cExp 4) (S6.mk 6 2 9 2 2 7) = [(S6.mk 1 2 0 1 2 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 0 1 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 2 3 2 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 1 3 1 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 1 2 7, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 0 1 7, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_329 : contrib0 (cExp 4) (S6.mk 6 2 9 2 8 1) = [(S6.mk 1 2 0 1 8 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 0 7 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 1 8 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 0 7 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_330 : contrib0 (cExp 4) (S6.mk 6 2 9 8 2 1) = [(S6.mk 1 2 0 7 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 6 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 7 2 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 6 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_331 : contrib0 (cExp 4) (S6.mk 6 2 15 2 2 1) = [(S6.mk 1 2 6 1 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 6 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 6 1 2 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 6 0 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 6 2 3 0 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_332 : contrib0 (cExp 4) (S6.mk 6 3 10 0 1 8) = [(S6.mk 2 0 3 0 0 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 3 4 0 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_333 : contrib0 (cExp 4) (S6.mk 6 3 10 6 1 2) = [(S6.mk 1 3 1 5 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 1 4 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 3 6 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 3 1 5 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 2 1 4 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_334 : contrib0 (cExp 4) (S6.mk 6 3 16 0 1 2) = [(S6.mk 2 0 9 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_335 : contrib0 (cExp 4) (S6.mk 6 4 11 4 0 3) = [(S6.mk 1 4 2 3 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 4 2 3 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_336 : contrib0 (cExp 4) (S6.mk 6 5 8 2 1 6) = [(S6.mk 2 2 1 2 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 5 2 2 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 4 2 1 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_337 : contrib0 (cExp 4) (S6.mk 6 5 8 8 1 0) = [(S6.mk 2 2 1 8 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_338 : contrib0 (cExp 4) (S6.mk 6 5 14 2 1 0) = [(S6.mk 1 5 5 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 4 5 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 2 7 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 5 5 1 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 4 5 0 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_339 : contrib0 (cExp 4) (S6.mk 6 6 9 0 0 7) = [(S6.mk 2 6 3 0 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_340 : contrib0 (cExp 4) (S6.mk 6 6 9 6 0 1) = [(S6.mk 1 6 0 5 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 6 0 5 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_341 : contrib0 (cExp 4) (S6.mk 6 8 9 2 2 1) = [(S6.mk 1 8 0 1 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 7 0 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 5 2 2 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 4 2 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 8 0 1 2 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 7 0 0 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_342 : contrib0 (cExp 4) (S6.mk 7 0 6 1 6 8) = [(S6.mk 3 0 0 1 6 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_343 : contrib0 (cExp 4) (S6.mk 7 0 6 1 12 2) = [] := by rfl
lemma contrib0_cExp4_344 : contrib0 (cExp 4) (S6.mk 7 0 6 7 6 2) = [] := by rfl
lemma contrib0_cExp4_345 : contrib0 (cExp 4) (S6.mk 7 0 8 1 2 10) = [(S6.mk 3 0 2 1 2 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_346 : contrib0 (cExp 4) (S6.mk 7 0 8 1 8 4) = [] := by rfl
lemma contrib0_cExp4_347 : contrib0 (cExp 4) (S6.mk 7 0 8 7 2 4) = [] := by rfl
lemma contrib0_cExp4_348 : contrib0 (cExp 4) (S6.mk 7 0 10 1 4 6) = [(S6.mk 2 0 1 0 4 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 1 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 1 0 4 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_349 : contrib0 (cExp 4) (S6.mk 7 0 10 1 10 0) = [(S6.mk 2 0 1 0 10 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 1 0 10 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_350 : contrib0 (cExp 4) (S6.mk 7 0 10 7 4 0) = [(S6.mk 2 0 1 6 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 1 6 4 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_351 : contrib0 (cExp 4) (S6.mk 7 0 12 1 0 8) = [(S6.mk 2 0 3 0 0 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 6 1 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 3 0 0 8, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_352 : contrib0 (cExp 4) (S6.mk 7 0 12 1 6 2) = [(S6.mk 2 0 3 0 6 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 3 0 6 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_353 : contrib0 (cExp 4) (S6.mk 7 0 12 7 0 2) = [(S6.mk 2 0 3 6 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 3 6 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 7 0 0 5 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_354 : contrib0 (cExp 4) (S6.mk 7 0 14 1 2 4) = [(S6.mk 2 0 5 0 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 5 0 2 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_355 : contrib0 (cExp 4) (S6.mk 7 0 16 1 4 0) = [(S6.mk 2 0 7 0 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 7 0 4 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_356 : contrib0 (cExp 4) (S6.mk 7 1 9 5 1 5) = [(S6.mk 2 1 0 4 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 0 3 0 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 1 3 5 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 3 4 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 1 0 4 1 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 0 0 3 0 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_357 : contrib0 (cExp 4) (S6.mk 7 1 11 5 3 1) = [(S6.mk 2 1 2 4 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 2 3 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 1 2 4 3 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 0 2 3 2 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_358 : contrib0 (cExp 4) (S6.mk 7 2 6 3 2 8) = [(S6.mk 3 2 0 3 2 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 0 2 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_359 : contrib0 (cExp 4) (S6.mk 7 2 6 3 8 2) = [] := by rfl
lemma contrib0_cExp4_360 : contrib0 (cExp 4) (S6.mk 7 2 6 9 2 2) = [] := by rfl
lemma contrib0_cExp4_361 : contrib0 (cExp 4) (S6.mk 7 2 8 3 4 4) = [] := by rfl
lemma contrib0_cExp4_362 : contrib0 (cExp 4) (S6.mk 7 2 10 3 6 0) = [(S6.mk 2 2 1 2 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 1 1 1 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 2 1 2 6 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 1 1 1 5 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_363 : contrib0 (cExp 4) (S6.mk 7 2 12 3 2 2) = [(S6.mk 2 2 3 2 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 1 3 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 2 3 2 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 1 3 1 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 7 2 0 1 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_364 : contrib0 (cExp 4) (S6.mk 7 3 7 1 1 9) = [(S6.mk 3 0 0 1 0 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 1 1 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 1 0 0 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_365 : contrib0 (cExp 4) (S6.mk 7 3 9 1 3 5) = [(S6.mk 2 3 0 0 3 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 1 2 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 3 1 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 3 0 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 0 0 3 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_366 : contrib0 (cExp 4) (S6.mk 7 3 11 1 5 1) = [(S6.mk 2 3 2 0 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 1 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 3 2 0 5 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_367 : contrib0 (cExp 4) (S6.mk 7 3 13 1 1 3) = [(S6.mk 2 3 4 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 6 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 3 4 0 1 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_368 : contrib0 (cExp 4) (S6.mk 7 4 6 5 4 2) = [] := by rfl
lemma contrib0_cExp4_369 : contrib0 (cExp 4) (S6.mk 7 4 10 5 2 0) = [(S6.mk 2 4 1 4 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 3 1 3 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 1 3 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 3 4 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 4 1 4 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 3 1 3 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_370 : contrib0 (cExp 4) (S6.mk 7 5 11 3 1 1) = [(S6.mk 2 5 2 2 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 4 2 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 2 4 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 5 2 2 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 4 2 1 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_371 : contrib0 (cExp 4) (S6.mk 7 6 6 1 6 2) = [] := by rfl
lemma contrib0_cExp4_372 : contrib0 (cExp 4) (S6.mk 7 6 8 1 2 4) = [(S6.mk 3 3 1 1 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 1 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_373 : contrib0 (cExp 4) (S6.mk 8 0 7 2 4 7) = [(S6.mk 4 0 1 2 4 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_374 : contrib0 (cExp 4) (S6.mk 8 0 7 2 10 1) = [] := by rfl
lemma contrib0_cExp4_375 : contrib0 (cExp 4) (S6.mk 8 0 7 8 4 1) = [] := by rfl
lemma contrib0_cExp4_376 : contrib0 (cExp 4) (S6.mk 8 1 6 6 1 6) = [(S6.mk 4 1 0 6 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 5 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_377 : contrib0 (cExp 4) (S6.mk 8 1 6 6 7 0) = [] := by rfl
lemma contrib0_cExp4_378 : contrib0 (cExp 4) (S6.mk 8 1 6 12 1 0) = [] := by rfl
lemma contrib0_cExp4_379 : contrib0 (cExp 4) (S6.mk 8 1 8 6 3 2) = [] := by rfl
lemma contrib0_cExp4_380 : contrib0 (cExp 4) (S6.mk 8 1 12 6 1 0) = [(S6.mk 3 1 3 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 3 4 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 1 3 5 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 6 0 3 4 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_381 : contrib0 (cExp 4) (S6.mk 8 3 6 2 3 6) = [(S6.mk 4 3 0 2 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 2 0 1 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_382 : contrib0 (cExp 4) (S6.mk 8 3 6 2 9 0) = [] := by rfl
lemma contrib0_cExp4_383 : contrib0 (cExp 4) (S6.mk 8 3 6 8 3 0) = [] := by rfl
lemma contrib0_cExp4_384 : contrib0 (cExp 4) (S6.mk 8 5 6 4 5 0) = [] := by rfl
lemma contrib0_cExp4_385 : contrib0 (cExp 4) (S6.mk 8 5 8 4 1 2) = [(S6.mk 4 2 1 4 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_386 : contrib0 (cExp 4) (S6.mk 10 0 7 4 4 3) = [] := by rfl
lemma contrib0_cExp4_387 : contrib0 (cExp 4) (S6.mk 10 0 9 4 0 5) = [(S6.mk 5 0 0 3 0 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 0 3 4 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 0 3 0 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_388 : contrib0 (cExp 4) (S6.mk 10 0 11 4 2 1) = [(S6.mk 5 0 2 3 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 2 3 2 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_389 : contrib0 (cExp 4) (S6.mk 10 1 6 2 1 8) = [(S6.mk 6 1 0 2 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 1 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_390 : contrib0 (cExp 4) (S6.mk 10 1 6 2 7 2) = [] := by rfl
lemma contrib0_cExp4_391 : contrib0 (cExp 4) (S6.mk 10 1 6 8 1 2) = [] := by rfl
lemma contrib0_cExp4_392 : contrib0 (cExp 4) (S6.mk 10 1 8 2 3 4) = [] := by rfl
lemma contrib0_cExp4_393 : contrib0 (cExp 4) (S6.mk 10 1 10 2 5 0) = [(S6.mk 5 1 1 1 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 1 0 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 5 1 1 1 5 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 8 0 1 0 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_394 : contrib0 (cExp 4) (S6.mk 10 1 12 2 1 2) = [(S6.mk 5 1 3 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 3 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 5 1 3 1 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 8 0 3 0 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 10 1 0 0 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_395 : contrib0 (cExp 4) (S6.mk 10 2 7 0 0 9) = [(S6.mk 6 2 1 0 0 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_396 : contrib0 (cExp 4) (S6.mk 10 2 7 0 6 3) = [] := by rfl
lemma contrib0_cExp4_397 : contrib0 (cExp 4) (S6.mk 10 2 7 6 0 3) = [] := by rfl
lemma contrib0_cExp4_398 : contrib0 (cExp 4) (S6.mk 10 2 9 0 2 5) = [(S6.mk 6 2 3 0 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_399 : contrib0 (cExp 4) (S6.mk 10 2 11 0 4 1) = [] := by rfl
lemma contrib0_cExp4_400 : contrib0 (cExp 4) (S6.mk 10 3 6 4 3 2) = [] := by rfl
lemma contrib0_cExp4_401 : contrib0 (cExp 4) (S6.mk 10 3 10 4 1 0) = [(S6.mk 5 3 1 3 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 2 1 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 6 0 3 4 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 3 1 3 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 8 2 1 2 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_402 : contrib0 (cExp 4) (S6.mk 10 4 7 2 2 3) = [(S6.mk 6 1 0 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_403 : contrib0 (cExp 4) (S6.mk 10 4 11 2 0 1) = [(S6.mk 5 4 2 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 4 2 1 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_404 : contrib0 (cExp 4) (S6.mk 10 5 6 0 5 2) = [] := by rfl
lemma contrib0_cExp4_405 : contrib0 (cExp 4) (S6.mk 10 5 8 0 1 4) = [(S6.mk 6 2 1 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_406 : contrib0 (cExp 4) (S6.mk 10 5 10 0 3 0) = [(S6.mk 6 2 3 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_407 : contrib0 (cExp 4) (S6.mk 10 7 6 2 1 2) = [] := by rfl
lemma contrib0_cExp4_408 : contrib0 (cExp 4) (S6.mk 10 8 7 0 0 3) = [] := by rfl
lemma contrib0_cExp4_409 : contrib0 (cExp 4) (S6.mk 11 0 6 5 0 6) = [(S6.mk 7 0 0 5 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_410 : contrib0 (cExp 4) (S6.mk 11 0 6 5 6 0) = [] := by rfl
lemma contrib0_cExp4_411 : contrib0 (cExp 4) (S6.mk 11 0 6 11 0 0) = [] := by rfl
lemma contrib0_cExp4_412 : contrib0 (cExp 4) (S6.mk 11 1 7 3 5 1) = [] := by rfl
lemma contrib0_cExp4_413 : contrib0 (cExp 4) (S6.mk 11 1 9 3 1 3) = [(S6.mk 6 1 0 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 6 1 0 2 1 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 9 0 0 1 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_414 : contrib0 (cExp 4) (S6.mk 11 2 6 1 2 6) = [(S6.mk 7 2 0 1 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 0 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_415 : contrib0 (cExp 4) (S6.mk 11 2 6 1 8 0) = [] := by rfl
lemma contrib0_cExp4_416 : contrib0 (cExp 4) (S6.mk 11 2 6 7 2 0) = [] := by rfl
lemma contrib0_cExp4_417 : contrib0 (cExp 4) (S6.mk 11 2 8 1 4 2) = [] := by rfl
lemma contrib0_cExp4_418 : contrib0 (cExp 4) (S6.mk 11 2 10 1 0 4) = [(S6.mk 6 2 1 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 1 0 0 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_419 : contrib0 (cExp 4) (S6.mk 11 2 12 1 2 0) = [(S6.mk 6 2 3 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 3 0 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_420 : contrib0 (cExp 4) (S6.mk 11 3 7 5 1 1) = [(S6.mk 7 0 0 5 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_421 : contrib0 (cExp 4) (S6.mk 11 4 8 3 0 2) = [] := by rfl
lemma contrib0_cExp4_422 : contrib0 (cExp 4) (S6.mk 11 5 7 1 3 1) = [(S6.mk 7 2 0 1 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp4_423 : contrib0 (cExp 4) (S6.mk 11 6 6 5 0 0) = [] := by rfl
lemma contrib0_cExp4_424 : contrib0 (cExp 4) (S6.mk 11 8 6 1 2 0) = [] := by rfl
lemma contrib0_cExp4_425 : contrib0 (cExp 4) (S6.mk 12 0 1 0 4 11) = [] := by rfl
lemma contrib0_cExp4_426 : contrib0 (cExp 4) (S6.mk 12 0 1 0 10 5) = [] := by rfl
lemma contrib0_cExp4_427 : contrib0 (cExp 4) (S6.mk 12 0 1 6 4 5) = [] := by rfl
lemma contrib0_cExp4_428 : contrib0 (cExp 4) (S6.mk 12 0 3 0 0 13) = [] := by rfl
lemma contrib0_cExp4_429 : contrib0 (cExp 4) (S6.mk 12 0 3 0 6 7) = [] := by rfl
lemma contrib0_cExp4_430 : contrib0 (cExp 4) (S6.mk 12 0 3 0 12 1) = [] := by rfl
lemma contrib0_cExp4_431 : contrib0 (cExp 4) (S6.mk 12 0 3 6 0 7) = [] := by rfl
lemma contrib0_cExp4_432 : contrib0 (cExp 4) (S6.mk 12 0 3 6 6 1) = [] := by rfl
lemma contrib0_cExp4_433 : contrib0 (cExp 4) (S6.mk 12 0 3 12 0 1) = [] := by rfl
lemma contrib0_cExp4_434 : contrib0 (cExp 4) (S6.mk 12 0 5 0 2 9) = [] := by rfl
lemma contrib0_cExp4_435 : contrib0 (cExp 4) (S6.mk 12 0 5 0 8 3) = [] := by rfl
lemma contrib0_cExp4_436 : contrib0 (cExp 4) (S6.mk 12 0 5 6 2 3) = [] := by rfl
lemma contrib0_cExp4_437 : contrib0 (cExp 4) (S6.mk 12 0 7 0 4 5) = [(S6.mk 8 0 1 0 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_438 : contrib0 (cExp 4) (S6.mk 12 0 9 0 0 7) = [(S6.mk 8 0 3 0 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_439 : contrib0 (cExp 4) (S6.mk 12 0 9 0 6 1) = [] := by rfl
lemma contrib0_cExp4_440 : contrib0 (cExp 4) (S6.mk 12 0 9 6 0 1) = [(S6.mk 7 0 0 5 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 5 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_441 : contrib0 (cExp 4) (S6.mk 12 0 11 0 2 3) = [] := by rfl
lemma contrib0_cExp4_442 : contrib0 (cExp 4) (S6.mk 12 0 15 0 0 1) = [] := by rfl
lemma contrib0_cExp4_443 : contrib0 (cExp 4) (S6.mk 12 1 0 4 1 10) = [] := by rfl
lemma contrib0_cExp4_444 : contrib0 (cExp 4) (S6.mk 12 1 0 4 7 4) = [] := by rfl
lemma contrib0_cExp4_445 : contrib0 (cExp 4) (S6.mk 12 1 2 4 3 6) = [] := by rfl
lemma contrib0_cExp4_446 : contrib0 (cExp 4) (S6.mk 12 1 2 4 9 0) = [] := by rfl
lemma contrib0_cExp4_447 : contrib0 (cExp 4) (S6.mk 12 1 2 10 3 0) = [] := by rfl
lemma contrib0_cExp4_448 : contrib0 (cExp 4) (S6.mk 12 1 4 4 5 2) = [] := by rfl
lemma contrib0_cExp4_449 : contrib0 (cExp 4) (S6.mk 12 1 6 4 1 4) = [] := by rfl
lemma contrib0_cExp4_450 : contrib0 (cExp 4) (S6.mk 12 1 8 4 3 0) = [] := by rfl
lemma contrib0_cExp4_451 : contrib0 (cExp 4) (S6.mk 12 2 1 2 0 11) = [] := by rfl
lemma contrib0_cExp4_452 : contrib0 (cExp 4) (S6.mk 12 2 3 2 2 7) = [] := by rfl
lemma contrib0_cExp4_453 : contrib0 (cExp 4) (S6.mk 12 2 3 2 8 1) = [] := by rfl
lemma contrib0_cExp4_454 : contrib0 (cExp 4) (S6.mk 12 2 3 8 2 1) = [] := by rfl
lemma contrib0_cExp4_455 : contrib0 (cExp 4) (S6.mk 12 2 5 2 4 3) = [] := by rfl
lemma contrib0_cExp4_456 : contrib0 (cExp 4) (S6.mk 12 2 9 2 2 1) = [(S6.mk 7 2 0 1 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 7 2 0 1 2 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 10 1 0 0 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_457 : contrib0 (cExp 4) (S6.mk 12 3 0 0 3 10) = [] := by rfl
lemma contrib0_cExp4_458 : contrib0 (cExp 4) (S6.mk 12 3 0 0 9 4) = [] := by rfl
lemma contrib0_cExp4_459 : contrib0 (cExp 4) (S6.mk 12 3 0 6 3 4) = [] := by rfl
lemma contrib0_cExp4_460 : contrib0 (cExp 4) (S6.mk 12 3 2 0 5 6) = [] := by rfl
lemma contrib0_cExp4_461 : contrib0 (cExp 4) (S6.mk 12 3 2 0 11 0) = [] := by rfl
lemma contrib0_cExp4_462 : contrib0 (cExp 4) (S6.mk 12 3 2 6 5 0) = [] := by rfl
lemma contrib0_cExp4_463 : contrib0 (cExp 4) (S6.mk 12 3 4 0 1 8) = [] := by rfl
lemma contrib0_cExp4_464 : contrib0 (cExp 4) (S6.mk 12 3 4 0 7 2) = [] := by rfl
lemma contrib0_cExp4_465 : contrib0 (cExp 4) (S6.mk 12 3 4 6 1 2) = [] := by rfl
lemma contrib0_cExp4_466 : contrib0 (cExp 4) (S6.mk 12 3 6 0 3 4) = [] := by rfl
lemma contrib0_cExp4_467 : contrib0 (cExp 4) (S6.mk 12 3 8 0 5 0) = [(S6.mk 8 0 1 0 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_468 : contrib0 (cExp 4) (S6.mk 12 3 10 0 1 2) = [(S6.mk 8 0 3 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_469 : contrib0 (cExp 4) (S6.mk 12 4 1 4 2 5) = [] := by rfl
lemma contrib0_cExp4_470 : contrib0 (cExp 4) (S6.mk 12 4 3 4 4 1) = [] := by rfl
lemma contrib0_cExp4_471 : contrib0 (cExp 4) (S6.mk 12 4 5 4 0 3) = [] := by rfl
lemma contrib0_cExp4_472 : contrib0 (cExp 4) (S6.mk 12 5 0 2 5 4) = [] := by rfl
lemma contrib0_cExp4_473 : contrib0 (cExp 4) (S6.mk 12 5 2 2 1 6) = [] := by rfl
lemma contrib0_cExp4_474 : contrib0 (cExp 4) (S6.mk 12 5 2 2 7 0) = [] := by rfl
lemma contrib0_cExp4_475 : contrib0 (cExp 4) (S6.mk 12 5 2 8 1 0) = [] := by rfl
lemma contrib0_cExp4_476 : contrib0 (cExp 4) (S6.mk 12 5 4 2 3 2) = [] := by rfl
lemma contrib0_cExp4_477 : contrib0 (cExp 4) (S6.mk 12 5 8 2 1 0) = [(S6.mk 8 2 1 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_478 : contrib0 (cExp 4) (S6.mk 12 6 1 0 4 5) = [] := by rfl
lemma contrib0_cExp4_479 : contrib0 (cExp 4) (S6.mk 12 6 3 0 0 7) = [] := by rfl
lemma contrib0_cExp4_480 : contrib0 (cExp 4) (S6.mk 12 6 3 0 6 1) = [] := by rfl
lemma contrib0_cExp4_481 : contrib0 (cExp 4) (S6.mk 12 6 3 6 0 1) = [] := by rfl
lemma contrib0_cExp4_482 : contrib0 (cExp 4) (S6.mk 12 6 5 0 2 3) = [] := by rfl
lemma contrib0_cExp4_483 : contrib0 (cExp 4) (S6.mk 12 6 9 0 0 1) = [] := by rfl
lemma contrib0_cExp4_484 : contrib0 (cExp 4) (S6.mk 12 7 0 4 1 4) = [] := by rfl
lemma contrib0_cExp4_485 : contrib0 (cExp 4) (S6.mk 12 7 2 4 3 0) = [] := by rfl
lemma contrib0_cExp4_486 : contrib0 (cExp 4) (S6.mk 12 8 1 2 0 5) = [] := by rfl
lemma contrib0_cExp4_487 : contrib0 (cExp 4) (S6.mk 12 8 3 2 2 1) = [] := by rfl
lemma contrib0_cExp4_488 : contrib0 (cExp 4) (S6.mk 12 9 0 0 3 4) = [] := by rfl
lemma contrib0_cExp4_489 : contrib0 (cExp 4) (S6.mk 12 9 2 0 5 0) = [] := by rfl
lemma contrib0_cExp4_490 : contrib0 (cExp 4) (S6.mk 12 9 4 0 1 2) = [] := by rfl
lemma contrib0_cExp4_491 : contrib0 (cExp 4) (S6.mk 12 11 2 2 1 0) = [] := by rfl
lemma contrib0_cExp4_492 : contrib0 (cExp 4) (S6.mk 12 12 3 0 0 1) = [] := by rfl
lemma contrib0_cExp4_493 : contrib0 (cExp 4) (S6.mk 13 0 0 1 6 8) = [] := by rfl
lemma contrib0_cExp4_494 : contrib0 (cExp 4) (S6.mk 13 0 0 1 12 2) = [] := by rfl
lemma contrib0_cExp4_495 : contrib0 (cExp 4) (S6.mk 13 0 0 7 0 8) = [] := by rfl
lemma contrib0_cExp4_496 : contrib0 (cExp 4) (S6.mk 13 0 0 7 6 2) = [] := by rfl
lemma contrib0_cExp4_497 : contrib0 (cExp 4) (S6.mk 13 0 2 1 2 10) = [] := by rfl
lemma contrib0_cExp4_498 : contrib0 (cExp 4) (S6.mk 13 0 2 1 8 4) = [] := by rfl
lemma contrib0_cExp4_499 : contrib0 (cExp 4) (S6.mk 13 0 2 7 2 4) = [] := by rfl
lemma contrib0_cExp4_500 : contrib0 (cExp 4) (S6.mk 13 0 4 1 4 6) = [] := by rfl
lemma contrib0_cExp4_501 : contrib0 (cExp 4) (S6.mk 13 0 4 1 10 0) = [] := by rfl
lemma contrib0_cExp4_502 : contrib0 (cExp 4) (S6.mk 13 0 4 7 4 0) = [] := by rfl
lemma contrib0_cExp4_503 : contrib0 (cExp 4) (S6.mk 13 0 6 1 0 8) = [(S6.mk 9 0 0 1 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_504 : contrib0 (cExp 4) (S6.mk 13 0 6 1 6 2) = [] := by rfl
lemma contrib0_cExp4_505 : contrib0 (cExp 4) (S6.mk 13 0 6 7 0 2) = [] := by rfl
lemma contrib0_cExp4_506 : contrib0 (cExp 4) (S6.mk 13 0 8 1 2 4) = [] := by rfl
lemma contrib0_cExp4_507 : contrib0 (cExp 4) (S6.mk 13 0 10 1 4 0) = [(S6.mk 8 0 1 0 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 1 0 4 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_508 : contrib0 (cExp 4) (S6.mk 13 0 12 1 0 2) = [(S6.mk 8 0 3 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 3 0 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_509 : contrib0 (cExp 4) (S6.mk 13 1 1 5 5 3) = [] := by rfl
lemma contrib0_cExp4_510 : contrib0 (cExp 4) (S6.mk 13 1 3 5 1 5) = [] := by rfl
lemma contrib0_cExp4_511 : contrib0 (cExp 4) (S6.mk 13 1 5 5 3 1) = [] := by rfl
lemma contrib0_cExp4_512 : contrib0 (cExp 4) (S6.mk 13 2 0 3 2 8) = [] := by rfl
lemma contrib0_cExp4_513 : contrib0 (cExp 4) (S6.mk 13 2 0 3 8 2) = [] := by rfl
lemma contrib0_cExp4_514 : contrib0 (cExp 4) (S6.mk 13 2 0 9 2 2) = [] := by rfl
lemma contrib0_cExp4_515 : contrib0 (cExp 4) (S6.mk 13 2 2 3 4 4) = [] := by rfl
lemma contrib0_cExp4_516 : contrib0 (cExp 4) (S6.mk 13 2 4 3 0 6) = [] := by rfl
lemma contrib0_cExp4_517 : contrib0 (cExp 4) (S6.mk 13 2 4 3 6 0) = [] := by rfl
lemma contrib0_cExp4_518 : contrib0 (cExp 4) (S6.mk 13 2 4 9 0 0) = [] := by rfl
lemma contrib0_cExp4_519 : contrib0 (cExp 4) (S6.mk 13 2 6 3 2 2) = [] := by rfl
lemma contrib0_cExp4_520 : contrib0 (cExp 4) (S6.mk 13 2 10 3 0 0) = [(S6.mk 8 2 1 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 2 1 2 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_521 : contrib0 (cExp 4) (S6.mk 13 3 1 1 1 9) = [] := by rfl
lemma contrib0_cExp4_522 : contrib0 (cExp 4) (S6.mk 13 3 1 1 7 3) = [] := by rfl
lemma contrib0_cExp4_523 : contrib0 (cExp 4) (S6.mk 13 3 1 7 1 3) = [] := by rfl
lemma contrib0_cExp4_524 : contrib0 (cExp 4) (S6.mk 13 3 3 1 3 5) = [] := by rfl
lemma contrib0_cExp4_525 : contrib0 (cExp 4) (S6.mk 13 3 5 1 5 1) = [] := by rfl
lemma contrib0_cExp4_526 : contrib0 (cExp 4) (S6.mk 13 3 7 1 1 3) = [(S6.mk 9 0 0 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_527 : contrib0 (cExp 4) (S6.mk 13 4 0 5 4 2) = [] := by rfl
lemma contrib0_cExp4_528 : contrib0 (cExp 4) (S6.mk 13 4 2 5 0 4) = [] := by rfl
lemma contrib0_cExp4_529 : contrib0 (cExp 4) (S6.mk 13 4 4 5 2 0) = [] := by rfl
lemma contrib0_cExp4_530 : contrib0 (cExp 4) (S6.mk 13 5 1 3 3 3) = [] := by rfl
lemma contrib0_cExp4_531 : contrib0 (cExp 4) (S6.mk 13 5 5 3 1 1) = [] := by rfl
lemma contrib0_cExp4_532 : contrib0 (cExp 4) (S6.mk 13 6 0 1 0 8) = [] := by rfl
lemma contrib0_cExp4_533 : contrib0 (cExp 4) (S6.mk 13 6 0 1 6 2) = [] := by rfl
lemma contrib0_cExp4_534 : contrib0 (cExp 4) (S6.mk 13 6 0 7 0 2) = [] := by rfl
lemma contrib0_cExp4_535 : contrib0 (cExp 4) (S6.mk 13 6 2 1 2 4) = [] := by rfl
lemma contrib0_cExp4_536 : contrib0 (cExp 4) (S6.mk 13 6 4 1 4 0) = [] := by rfl
lemma contrib0_cExp4_537 : contrib0 (cExp 4) (S6.mk 13 6 6 1 0 2) = [] := by rfl
lemma contrib0_cExp4_538 : contrib0 (cExp 4) (S6.mk 13 8 0 3 2 2) = [] := by rfl
lemma contrib0_cExp4_539 : contrib0 (cExp 4) (S6.mk 13 8 4 3 0 0) = [] := by rfl
lemma contrib0_cExp4_540 : contrib0 (cExp 4) (S6.mk 13 9 1 1 1 3) = [] := by rfl
lemma contrib0_cExp4_541 : contrib0 (cExp 4) (S6.mk 13 12 0 1 0 2) = [] := by rfl
lemma contrib0_cExp4_542 : contrib0 (cExp 4) (S6.mk 14 0 1 2 4 7) = [] := by rfl
lemma contrib0_cExp4_543 : contrib0 (cExp 4) (S6.mk 14 0 1 2 10 1) = [] := by rfl
lemma contrib0_cExp4_544 : contrib0 (cExp 4) (S6.mk 14 0 1 8 4 1) = [] := by rfl
lemma contrib0_cExp4_545 : contrib0 (cExp 4) (S6.mk 14 0 3 2 0 9) = [] := by rfl
lemma contrib0_cExp4_546 : contrib0 (cExp 4) (S6.mk 14 0 3 2 6 3) = [] := by rfl
lemma contrib0_cExp4_547 : contrib0 (cExp 4) (S6.mk 14 0 3 8 0 3) = [] := by rfl
lemma contrib0_cExp4_548 : contrib0 (cExp 4) (S6.mk 14 0 5 2 2 5) = [] := by rfl
lemma contrib0_cExp4_549 : contrib0 (cExp 4) (S6.mk 14 0 7 2 4 1) = [] := by rfl
lemma contrib0_cExp4_550 : contrib0 (cExp 4) (S6.mk 14 0 9 2 0 3) = [(S6.mk 9 0 0 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 1 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_551 : contrib0 (cExp 4) (S6.mk 14 1 0 0 1 12) = [] := by rfl
lemma contrib0_cExp4_552 : contrib0 (cExp 4) (S6.mk 14 1 0 0 7 6) = [] := by rfl
lemma contrib0_cExp4_553 : contrib0 (cExp 4) (S6.mk 14 1 0 0 13 0) = [] := by rfl
lemma contrib0_cExp4_554 : contrib0 (cExp 4) (S6.mk 14 1 0 6 1 6) = [] := by rfl
lemma contrib0_cExp4_555 : contrib0 (cExp 4) (S6.mk 14 1 0 6 7 0) = [] := by rfl
lemma contrib0_cExp4_556 : contrib0 (cExp 4) (S6.mk 14 1 0 12 1 0) = [] := by rfl
lemma contrib0_cExp4_557 : contrib0 (cExp 4) (S6.mk 14 1 2 0 3 8) = [] := by rfl
lemma contrib0_cExp4_558 : contrib0 (cExp 4) (S6.mk 14 1 2 0 9 2) = [] := by rfl
lemma contrib0_cExp4_559 : contrib0 (cExp 4) (S6.mk 14 1 2 6 3 2) = [] := by rfl
lemma contrib0_cExp4_560 : contrib0 (cExp 4) (S6.mk 14 1 4 0 5 4) = [] := by rfl
lemma contrib0_cExp4_561 : contrib0 (cExp 4) (S6.mk 14 1 6 0 1 6) = [(S6.mk 10 1 0 0 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_562 : contrib0 (cExp 4) (S6.mk 14 1 6 0 7 0) = [] := by rfl
lemma contrib0_cExp4_563 : contrib0 (cExp 4) (S6.mk 14 1 6 6 1 0) = [] := by rfl
lemma contrib0_cExp4_564 : contrib0 (cExp 4) (S6.mk 14 1 8 0 3 2) = [] := by rfl
lemma contrib0_cExp4_565 : contrib0 (cExp 4) (S6.mk 14 1 12 0 1 0) = [] := by rfl
lemma contrib0_cExp4_566 : contrib0 (cExp 4) (S6.mk 14 2 1 4 0 7) = [] := by rfl
lemma contrib0_cExp4_567 : contrib0 (cExp 4) (S6.mk 14 2 1 4 6 1) = [] := by rfl
lemma contrib0_cExp4_568 : contrib0 (cExp 4) (S6.mk 14 2 1 10 0 1) = [] := by rfl
lemma contrib0_cExp4_569 : contrib0 (cExp 4) (S6.mk 14 2 3 4 2 3) = [] := by rfl
lemma contrib0_cExp4_570 : contrib0 (cExp 4) (S6.mk 14 2 7 4 0 1) = [] := by rfl
lemma contrib0_cExp4_571 : contrib0 (cExp 4) (S6.mk 14 3 0 2 3 6) = [] := by rfl
lemma contrib0_cExp4_572 : contrib0 (cExp 4) (S6.mk 14 3 0 2 9 0) = [] := by rfl
lemma contrib0_cExp4_573 : contrib0 (cExp 4) (S6.mk 14 3 0 8 3 0) = [] := by rfl
lemma contrib0_cExp4_574 : contrib0 (cExp 4) (S6.mk 14 3 2 2 5 2) = [] := by rfl
lemma contrib0_cExp4_575 : contrib0 (cExp 4) (S6.mk 14 3 4 2 1 4) = [] := by rfl
lemma contrib0_cExp4_576 : contrib0 (cExp 4) (S6.mk 14 3 6 2 3 0) = [] := by rfl
lemma contrib0_cExp4_577 : contrib0 (cExp 4) (S6.mk 14 4 1 0 2 7) = [] := by rfl
lemma contrib0_cExp4_578 : contrib0 (cExp 4) (S6.mk 14 4 1 0 8 1) = [] := by rfl
lemma contrib0_cExp4_579 : contrib0 (cExp 4) (S6.mk 14 4 1 6 2 1) = [] := by rfl
lemma contrib0_cExp4_580 : contrib0 (cExp 4) (S6.mk 14 4 3 0 4 3) = [] := by rfl
lemma contrib0_cExp4_581 : contrib0 (cExp 4) (S6.mk 14 4 5 0 0 5) = [] := by rfl
lemma contrib0_cExp4_582 : contrib0 (cExp 4) (S6.mk 14 4 7 0 2 1) = [(S6.mk 10 1 0 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp4_583 : contrib0 (cExp 4) (S6.mk 14 5 0 4 5 0) = [] := by rfl
lemma contrib0_cExp4_584 : contrib0 (cExp 4) (S6.mk 14 5 2 4 1 2) = [] := by rfl
lemma contrib0_cExp4_585 : contrib0 (cExp 4) (S6.mk 14 6 1 2 4 1) = [] := by rfl
lemma contrib0_cExp4_586 : contrib0 (cExp 4) (S6.mk 14 6 3 2 0 3) = [] := by rfl
lemma contrib0_cExp4_587 : contrib0 (cExp 4) (S6.mk 14 7 0 0 1 6) = [] := by rfl
lemma contrib0_cExp4_588 : contrib0 (cExp 4) (S6.mk 14 7 0 0 7 0) = [] := by rfl
lemma contrib0_cExp4_589 : contrib0 (cExp 4) (S6.mk 14 7 0 6 1 0) = [] := by rfl
lemma contrib0_cExp4_590 : contrib0 (cExp 4) (S6.mk 14 7 2 0 3 2) = [] := by rfl
lemma contrib0_cExp4_591 : contrib0 (cExp 4) (S6.mk 14 7 6 0 1 0) = [] := by rfl
lemma contrib0_cExp4_592 : contrib0 (cExp 4) (S6.mk 14 8 1 4 0 1) = [] := by rfl
lemma contrib0_cExp4_593 : contrib0 (cExp 4) (S6.mk 14 9 0 2 3 0) = [] := by rfl
lemma contrib0_cExp4_594 : contrib0 (cExp 4) (S6.mk 14 10 1 0 2 1) = [] := by rfl
lemma contrib0_cExp4_595 : contrib0 (cExp 4) (S6.mk 14 13 0 0 1 0) = [] := by rfl
lemma contrib0_cExp4_596 : contrib0 (cExp 4) (S6.mk 15 0 0 3 0 10) = [] := by rfl
lemma contrib0_cExp4_597 : contrib0 (cExp 4) (S6.mk 15 0 0 3 6 4) = [] := by rfl
lemma contrib0_cExp4_598 : contrib0 (cExp 4) (S6.mk 15 0 2 3 2 6) = [] := by rfl
lemma contrib0_cExp4_599 : contrib0 (cExp 4) (S6.mk 15 0 2 3 8 0) = [] := by rfl
lemma contrib0_cExp4_600 : contrib0 (cExp 4) (S6.mk 15 0 2 9 2 0) = [] := by rfl
lemma contrib0_cExp4_601 : contrib0 (cExp 4) (S6.mk 15 0 4 3 4 2) = [] := by rfl
lemma contrib0_cExp4_602 : contrib0 (cExp 4) (S6.mk 15 0 6 3 0 4) = [] := by rfl
lemma contrib0_cExp4_603 : contrib0 (cExp 4) (S6.mk 15 0 8 3 2 0) = [] := by rfl
lemma contrib0_cExp4_604 : contrib0 (cExp 4) (S6.mk 15 1 1 1 5 5) = [] := by rfl
lemma contrib0_cExp4_605 : contrib0 (cExp 4) (S6.mk 15 1 3 1 1 7) = [] := by rfl
lemma contrib0_cExp4_606 : contrib0 (cExp 4) (S6.mk 15 1 3 1 7 1) = [] := by rfl
lemma contrib0_cExp4_607 : contrib0 (cExp 4) (S6.mk 15 1 3 7 1 1) = [] := by rfl
lemma contrib0_cExp4_608 : contrib0 (cExp 4) (S6.mk 15 1 5 1 3 3) = [] := by rfl
lemma contrib0_cExp4_609 : contrib0 (cExp 4) (S6.mk 15 1 9 1 1 1) = [(S6.mk 10 1 0 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 0 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp4_610 : contrib0 (cExp 4) (S6.mk 15 2 0 5 2 4) = [] := by rfl
lemma contrib0_cExp4_611 : contrib0 (cExp 4) (S6.mk 15 2 2 5 4 0) = [] := by rfl
lemma contrib0_cExp4_612 : contrib0 (cExp 4) (S6.mk 15 2 4 5 0 2) = [] := by rfl
lemma contrib0_cExp4_613 : contrib0 (cExp 4) (S6.mk 15 3 1 3 1 5) = [] := by rfl
lemma contrib0_cExp4_614 : contrib0 (cExp 4) (S6.mk 15 3 3 3 3 1) = [] := by rfl
lemma contrib0_cExp4_615 : contrib0 (cExp 4) (S6.mk 15 4 0 1 4 4) = [] := by rfl
lemma contrib0_cExp4_616 : contrib0 (cExp 4) (S6.mk 15 4 2 1 0 6) = [] := by rfl
lemma contrib0_cExp4_617 : contrib0 (cExp 4) (S6.mk 15 4 2 1 6 0) = [] := by rfl
lemma contrib0_cExp4_618 : contrib0 (cExp 4) (S6.mk 15 4 2 7 0 0) = [] := by rfl
lemma contrib0_cExp4_619 : contrib0 (cExp 4) (S6.mk 15 4 4 1 2 2) = [] := by rfl
lemma contrib0_cExp4_620 : contrib0 (cExp 4) (S6.mk 15 4 8 1 0 0) = [] := by rfl
lemma contrib0_cExp4_621 : contrib0 (cExp 4) (S6.mk 15 6 0 3 0 4) = [] := by rfl
lemma contrib0_cExp4_622 : contrib0 (cExp 4) (S6.mk 15 6 2 3 2 0) = [] := by rfl
lemma contrib0_cExp4_623 : contrib0 (cExp 4) (S6.mk 15 7 3 1 1 1) = [] := by rfl
lemma contrib0_cExp4_624 : contrib0 (cExp 4) (S6.mk 15 10 2 1 0 0) = [] := by rfl
lemma contrib0_cExp4_625 : contrib0 (cExp 4) (S6.mk 16 0 1 4 4 3) = [] := by rfl
lemma contrib0_cExp4_626 : contrib0 (cExp 4) (S6.mk 16 0 3 4 0 5) = [] := by rfl
lemma contrib0_cExp4_627 : contrib0 (cExp 4) (S6.mk 16 0 5 4 2 1) = [] := by rfl
lemma contrib0_cExp4_628 : contrib0 (cExp 4) (S6.mk 16 1 0 2 1 8) = [] := by rfl
lemma contrib0_cExp4_629 : contrib0 (cExp 4) (S6.mk 16 1 0 2 7 2) = [] := by rfl
lemma contrib0_cExp4_630 : contrib0 (cExp 4) (S6.mk 16 1 0 8 1 2) = [] := by rfl
lemma contrib0_cExp4_631 : contrib0 (cExp 4) (S6.mk 16 1 2 2 3 4) = [] := by rfl
lemma contrib0_cExp4_632 : contrib0 (cExp 4) (S6.mk 16 1 4 2 5 0) = [] := by rfl
lemma contrib0_cExp4_633 : contrib0 (cExp 4) (S6.mk 16 1 6 2 1 2) = [] := by rfl
lemma contrib0_cExp4_634 : contrib0 (cExp 4) (S6.mk 16 2 1 0 0 9) = [] := by rfl
lemma contrib0_cExp4_635 : contrib0 (cExp 4) (S6.mk 16 2 1 0 6 3) = [] := by rfl
lemma contrib0_cExp4_636 : contrib0 (cExp 4) (S6.mk 16 2 1 6 0 3) = [] := by rfl
lemma contrib0_cExp4_637 : contrib0 (cExp 4) (S6.mk 16 2 3 0 2 5) = [] := by rfl
lemma contrib0_cExp4_638 : contrib0 (cExp 4) (S6.mk 16 2 5 0 4 1) = [] := by rfl
lemma contrib0_cExp4_639 : contrib0 (cExp 4) (S6.mk 16 2 7 0 0 3) = [] := by rfl
lemma contrib0_cExp4_640 : contrib0 (cExp 4) (S6.mk 16 3 0 4 3 2) = [] := by rfl
lemma contrib0_cExp4_641 : contrib0 (cExp 4) (S6.mk 16 3 4 4 1 0) = [] := by rfl
lemma contrib0_cExp4_642 : contrib0 (cExp 4) (S6.mk 16 4 1 2 2 3) = [] := by rfl
lemma contrib0_cExp4_643 : contrib0 (cExp 4) (S6.mk 16 4 5 2 0 1) = [] := by rfl
lemma contrib0_cExp4_644 : contrib0 (cExp 4) (S6.mk 16 5 0 0 5 2) = [] := by rfl
lemma contrib0_cExp4_645 : contrib0 (cExp 4) (S6.mk 16 5 2 0 1 4) = [] := by rfl
lemma contrib0_cExp4_646 : contrib0 (cExp 4) (S6.mk 16 5 4 0 3 0) = [] := by rfl
lemma contrib0_cExp4_647 : contrib0 (cExp 4) (S6.mk 16 7 0 2 1 2) = [] := by rfl
lemma contrib0_cExp4_648 : contrib0 (cExp 4) (S6.mk 16 8 1 0 0 3) = [] := by rfl
lemma contrib0_cExp4_649 : contrib0 (cExp 4) (S6.mk 17 0 0 5 0 6) = [] := by rfl
lemma contrib0_cExp4_650 : contrib0 (cExp 4) (S6.mk 17 0 0 5 6 0) = [] := by rfl
lemma contrib0_cExp4_651 : contrib0 (cExp 4) (S6.mk 17 0 0 11 0 0) = [] := by rfl
lemma contrib0_cExp4_652 : contrib0 (cExp 4) (S6.mk 17 0 2 5 2 2) = [] := by rfl
lemma contrib0_cExp4_653 : contrib0 (cExp 4) (S6.mk 17 0 6 5 0 0) = [] := by rfl
lemma contrib0_cExp4_654 : contrib0 (cExp 4) (S6.mk 17 1 1 3 5 1) = [] := by rfl
lemma contrib0_cExp4_655 : contrib0 (cExp 4) (S6.mk 17 1 3 3 1 3) = [] := by rfl
lemma contrib0_cExp4_656 : contrib0 (cExp 4) (S6.mk 17 2 0 1 2 6) = [] := by rfl
lemma contrib0_cExp4_657 : contrib0 (cExp 4) (S6.mk 17 2 0 1 8 0) = [] := by rfl
lemma contrib0_cExp4_658 : contrib0 (cExp 4) (S6.mk 17 2 0 7 2 0) = [] := by rfl
lemma contrib0_cExp4_659 : contrib0 (cExp 4) (S6.mk 17 2 2 1 4 2) = [] := by rfl
lemma contrib0_cExp4_660 : contrib0 (cExp 4) (S6.mk 17 2 4 1 0 4) = [] := by rfl
lemma contrib0_cExp4_661 : contrib0 (cExp 4) (S6.mk 17 2 6 1 2 0) = [] := by rfl
lemma contrib0_cExp4_662 : contrib0 (cExp 4) (S6.mk 17 3 1 5 1 1) = [] := by rfl
lemma contrib0_cExp4_663 : contrib0 (cExp 4) (S6.mk 17 4 0 3 4 0) = [] := by rfl
lemma contrib0_cExp4_664 : contrib0 (cExp 4) (S6.mk 17 4 2 3 0 2) = [] := by rfl
lemma contrib0_cExp4_665 : contrib0 (cExp 4) (S6.mk 17 5 1 1 3 1) = [] := by rfl
lemma contrib0_cExp4_666 : contrib0 (cExp 4) (S6.mk 17 6 0 5 0 0) = [] := by rfl
lemma contrib0_cExp4_667 : contrib0 (cExp 4) (S6.mk 17 8 0 1 2 0) = [] := by rfl
lemma contrib0_cExp4_668 : contrib0 (cExp 4) (S6.mk 18 0 1 0 4 5) = [] := by rfl
lemma contrib0_cExp4_669 : contrib0 (cExp 4) (S6.mk 18 0 3 0 0 7) = [] := by rfl
lemma contrib0_cExp4_670 : contrib0 (cExp 4) (S6.mk 18 0 3 0 6 1) = [] := by rfl
lemma contrib0_cExp4_671 : contrib0 (cExp 4) (S6.mk 18 0 3 6 0 1) = [] := by rfl
lemma contrib0_cExp4_672 : contrib0 (cExp 4) (S6.mk 18 0 5 0 2 3) = [] := by rfl
lemma contrib0_cExp4_673 : contrib0 (cExp 4) (S6.mk 18 0 9 0 0 1) = [] := by rfl
lemma contrib0_cExp4_674 : contrib0 (cExp 4) (S6.mk 18 1 0 4 1 4) = [] := by rfl
lemma contrib0_cExp4_675 : contrib0 (cExp 4) (S6.mk 18 1 2 4 3 0) = [] := by rfl
lemma contrib0_cExp4_676 : contrib0 (cExp 4) (S6.mk 18 2 1 2 0 5) = [] := by rfl
lemma contrib0_cExp4_677 : contrib0 (cExp 4) (S6.mk 18 2 3 2 2 1) = [] := by rfl
lemma contrib0_cExp4_678 : contrib0 (cExp 4) (S6.mk 18 3 0 0 3 4) = [] := by rfl
lemma contrib0_cExp4_679 : contrib0 (cExp 4) (S6.mk 18 3 2 0 5 0) = [] := by rfl
lemma contrib0_cExp4_680 : contrib0 (cExp 4) (S6.mk 18 3 4 0 1 2) = [] := by rfl
lemma contrib0_cExp4_681 : contrib0 (cExp 4) (S6.mk 18 5 2 2 1 0) = [] := by rfl
lemma contrib0_cExp4_682 : contrib0 (cExp 4) (S6.mk 18 6 3 0 0 1) = [] := by rfl
lemma contrib0_cExp4_683 : contrib0 (cExp 4) (S6.mk 19 0 0 1 0 8) = [] := by rfl
lemma contrib0_cExp4_684 : contrib0 (cExp 4) (S6.mk 19 0 0 1 6 2) = [] := by rfl
lemma contrib0_cExp4_685 : contrib0 (cExp 4) (S6.mk 19 0 0 7 0 2) = [] := by rfl
lemma contrib0_cExp4_686 : contrib0 (cExp 4) (S6.mk 19 0 2 1 2 4) = [] := by rfl
lemma contrib0_cExp4_687 : contrib0 (cExp 4) (S6.mk 19 0 4 1 4 0) = [] := by rfl
lemma contrib0_cExp4_688 : contrib0 (cExp 4) (S6.mk 19 0 6 1 0 2) = [] := by rfl
lemma contrib0_cExp4_689 : contrib0 (cExp 4) (S6.mk 19 2 0 3 2 2) = [] := by rfl
lemma contrib0_cExp4_690 : contrib0 (cExp 4) (S6.mk 19 2 4 3 0 0) = [] := by rfl
lemma contrib0_cExp4_691 : contrib0 (cExp 4) (S6.mk 19 3 1 1 1 3) = [] := by rfl
lemma contrib0_cExp4_692 : contrib0 (cExp 4) (S6.mk 19 6 0 1 0 2) = [] := by rfl
lemma contrib0_cExp4_693 : contrib0 (cExp 4) (S6.mk 20 0 1 2 4 1) = [] := by rfl
lemma contrib0_cExp4_694 : contrib0 (cExp 4) (S6.mk 20 0 3 2 0 3) = [] := by rfl
lemma contrib0_cExp4_695 : contrib0 (cExp 4) (S6.mk 20 1 0 0 1 6) = [] := by rfl
lemma contrib0_cExp4_696 : contrib0 (cExp 4) (S6.mk 20 1 0 0 7 0) = [] := by rfl
lemma contrib0_cExp4_697 : contrib0 (cExp 4) (S6.mk 20 1 0 6 1 0) = [] := by rfl
lemma contrib0_cExp4_698 : contrib0 (cExp 4) (S6.mk 20 1 2 0 3 2) = [] := by rfl
lemma contrib0_cExp4_699 : contrib0 (cExp 4) (S6.mk 20 1 6 0 1 0) = [] := by rfl
lemma contrib0_cExp4_700 : contrib0 (cExp 4) (S6.mk 20 2 1 4 0 1) = [] := by rfl
lemma contrib0_cExp4_701 : contrib0 (cExp 4) (S6.mk 20 3 0 2 3 0) = [] := by rfl
lemma contrib0_cExp4_702 : contrib0 (cExp 4) (S6.mk 20 4 1 0 2 1) = [] := by rfl
lemma contrib0_cExp4_703 : contrib0 (cExp 4) (S6.mk 20 7 0 0 1 0) = [] := by rfl
lemma contrib0_cExp4_704 : contrib0 (cExp 4) (S6.mk 21 0 0 3 0 4) = [] := by rfl
lemma contrib0_cExp4_705 : contrib0 (cExp 4) (S6.mk 21 0 2 3 2 0) = [] := by rfl
lemma contrib0_cExp4_706 : contrib0 (cExp 4) (S6.mk 21 1 3 1 1 1) = [] := by rfl
lemma contrib0_cExp4_707 : contrib0 (cExp 4) (S6.mk 21 4 2 1 0 0) = [] := by rfl
lemma contrib0_cExp4_708 : contrib0 (cExp 4) (S6.mk 22 1 0 2 1 2) = [] := by rfl
lemma contrib0_cExp4_709 : contrib0 (cExp 4) (S6.mk 22 2 1 0 0 3) = [] := by rfl
lemma contrib0_cExp4_710 : contrib0 (cExp 4) (S6.mk 23 0 0 5 0 0) = [] := by rfl
lemma contrib0_cExp4_711 : contrib0 (cExp 4) (S6.mk 23 2 0 1 2 0) = [] := by rfl
lemma contrib0_cExp4_712 : contrib0 (cExp 4) (S6.mk 24 0 3 0 0 1) = [] := by rfl
lemma contrib0_cExp4_713 : contrib0 (cExp 4) (S6.mk 25 0 0 1 0 2) = [] := by rfl
lemma contrib0_cExp4_714 : contrib0 (cExp 4) (S6.mk 26 1 0 0 1 0) = [] := by rfl

end HodgeComputer.CycleQ2
